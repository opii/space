"""Watch the Mathlib work that would fill the "Not yet in Mathlib" gaps of the site's 🔷 boxes.

  python3 tools/mathlib_watch.py

For each watched topic it prints:
- the state of the Mathlib pull requests that bring it (open, draft, merged, closed);
- whether Mathlib master already has matching files, and whether the installed `lean/` has them too;
- which pages' 🔷 boxes still name the topic after "Not yet in Mathlib", so you know what to refresh.

It makes a handful of requests to the public GitHub API without authentication. Set GITHUB_TOKEN to raise the
rate limit. When something has landed, follow the "Lean and Mathlib" section of CLAUDE.md:
`cd lean && lake update && lake exe cache get && lake build`, then `python3 tools/lean_links.py` (and `--live`),
then rewrite the affected boxes.
"""
import json, os, pathlib, re, sys, urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from registry import load   # noqa: E402
API = 'https://api.github.com/repos/leanprover-community/mathlib4'
LOCAL = ROOT / 'lean' / '.lake' / 'packages' / 'mathlib' / 'Mathlib'

# topic, pull requests that bring it, a pattern for Mathlib file paths, a pattern for the boxes' "not yet" text
WATCH = [
    ('Riemann curvature tensor', [45069, 36036], r'Geometry/Manifold/.*Curvature',
     r'curvature tensor|riemann curvature|sectional curvature|gaussian curvature|theorema egregium'),
    ('Christoffel symbols', [36036, 43042], r'Christoffel', r'christoffel'),
    ('Geodesics, exponential map, parallel transport', [36036, 34288],
     r'Geometry/Manifold/.*(Geodesic|ExpMap|Exponential|ParallelTransport)',
     r'geodesic|exponential map|normal coordinates|parallel transport'),
    ('Ehresmann connections', [36036], r'Ehresmann', r'ehresmann'),
    ('Principal bundles with a connection', [38374, 36036], r'Principal\w*Bundle', r'principal bundle'),
    ('Lorentzian (indefinite) metrics', [38194], r'Lorentz|PseudoRiemannian|IndefiniteMetric', r'lorentzian metric'),
    ('Frenet–Serret frame of curves', [38348, 36731], r'Frenet', r'frenet'),
    ('Models of the hyperbolic plane: the disc, Klein, the hyperboloid; horocycles', [47850, 47853],
     r'UnitDisc/(?!Basic)|Hyperboloid|PoincareDisc|KleinDisc|KleinModel|Horocycle|Hypercycle',
     r'hyperbolic metric of the disc|hyperboloid model|horocycle'),
    ('Planar graphs and graphs drawn on a surface', [16074, 31243],
     r'Combinatorics/.*(Planar|CombinatorialMap)', r'graphs drawn on a surface|planar graph'),
    ('Box-counting (Minkowski) dimension', [42041],
     r'MetricSpace/.*(Minkowski|BoxDim|BoxCounting)', r'box dimension|box-counting'),
    # no pull request is known for this one (2026-12-27): the file pattern alone keeps the watch
    ('Calculus of variations: the Euler–Lagrange equations and Noether\'s theorem', [],
     r'EulerLagrange|CalculusOfVariations|Calculus/Variation|Mechanics/', r'euler–lagrange|noether\'s theorem'),
    ('Legendre transform (convex conjugate) and Fenchel–Moreau duality', [47864],
     r'Analysis/Convex/.*(Fenchel|Conjugate|Legendre)', r'legendre transform'),
    # no pull request is known for this one (2026-12-27); LeftInvariantDerivation.lean is something else
    ('Left-invariant Riemannian metrics on Lie groups and their curvature', [],
     r'LeftInvariant(?!Derivation)|InvariantMetric|InvariantRiemannian', r'left-invariant riemannian metric'),
    # no pull request is known for this one either (2026-12-27)
    ('Poisson brackets, symplectic manifolds and Hamiltonian flows', [],
     r'Geometry/Manifold/.*Symplectic|PoissonBracket|PoissonAlgebra|HamiltonianFlow|HamiltonianVectorField',
     r'poisson bracket|symplectic manifold'),
    # no pull request is known for this one (2026-12-27); it needs the curvature tensor first
    ('Ricci tensor of a Riemannian metric and the Ricci flow', [],
     r'Geometry/Manifold/.*Ricci|RicciFlow|RicciTensor', r'ricci tensor|ricci flow'),
    # no pull request is known for these two (2026-12-27); Schur's form is proved in lean/SpaceLean/NormalForms.lean
    ('Jordan normal form', [], r'JordanNormalForm|JordanCanonical|JordanBlock', r'jordan normal form|jordan canonical'),
    ('Schur triangular form (unitary triangularization)', [], r'SchurTriangul|SchurDecomposition|SchurForm',
     r"schur's triangular form|schur decomposition|schur triangul"),
    # no pull request is known (2026-12-28); a TODO of Mathlib's MatrixExponential.lean, proved in lean/SpaceLean/MatrixExp.lean
    ('Determinant of the matrix exponential (det exp A = exp tr A)', [], r'MatrixExponential/(Det|Trace)|ExpDet',
     r'\\det e\^'),
    # no pull request is known for these two (2026-12-28); the integer of RP 70.1 is proved in lean/SpaceLean/Logarithm.lean
    ('Winding number of a closed plane curve and the residue theorem', [],
     r'Analysis/Complex/.*(Winding|Residue)', r'winding number|residue theorem'),
    ('Logarithm of a matrix', [], r'Matrix\w*Log|MatrixLogarithm', r'logarithm of a matrix'),
    # no pull request is known (2026-12-28); Mathlib has the prime number theorem and Dirichlet's theorem
    ("Mertens' theorems and the logarithmic integral", [], r'NumberTheory/(Mertens|LogIntegral|LogarithmicIntegral)',
     r"mertens' theorems|logarithmic integral"),
    # no pull request is known (2026-12-28); Mathlib's Kaehler files are the differentials of a ring, not manifolds
    # no pull request is known for these two (2026-12-28); Mathlib has the exterior derivative on a normed space
    ('Differential forms on manifolds: integration, Stokes, orientation, de Rham cohomology', [],
     r'Geometry/Manifold/.*(DifferentialForm|DeRham|Orientation|Stokes)|DeRham', r'de rham|integral of a form|orientation of'),
    ('Holonomy of a connection', [], r'Holonomy', r'holonomy'),
    # no pull request is known (2026-12-28); Mathlib has flows and omega-limit sets
    ('Lyapunov stability, Lyapunov functions and LaSalle\'s principle', [], r'Dynamics/.*(Lyapunov|Stability|LaSalle)',
     r'lyapunov stability|lyapunov function|lasalle'),
    ('The Laplace transform and the Z-transform, Lerch\'s uniqueness theorem', [], r'(LaplaceTransform|ZTransform)',
     r'laplace transform|z-transform'),
    ('The min-max principle of Courant and Fischer, the eigenvalue problem of a pair of forms', [], r'(CourantFischer|MinMax|GeneralizedEigen)',
     r'courant.fischer|min-max principle|generalized eigenvalue problem'),
    ('The Heisenberg uncertainty inequality, pointwise convergence of Fourier series (Dirichlet kernel), the Gibbs phenomenon', [],
     r'(Uncertainty|DirichletKernel|Gibbs)', r'uncertainty principle|uncertainty inequality|dirichlet kernel|gibbs phenomenon'),
    ('The sampling theorem, the fast Fourier transform as an algorithm, the Donoho–Stark inequality', [],
     r'(Sampling|Shannon|FFT|FastFourier)', r'sampling theorem|fast fourier|donoho'),
    ('Wavelets, the Haar basis, multiresolution analysis', [], r'(Wavelet|HaarBasis|Multiresolution)',
     r'wavelet|haar basis|multiresolution'),
    ('Kähler and Calabi–Yau manifolds, Chern classes of complex manifolds', [],
     r'Geometry/Manifold/.*(Kahler|Kaehler|CalabiYau|Chern)', r'kähler manifold|kaehler manifold|calabi|chern class'),
    # quantum mechanics (the guides to Gustafson & Sigal; their Lean files are lean/SpaceLean/QM*.lean)
    ("Unbounded self-adjoint operators: Stone's theorem, the Kato–Rellich theorem, the spectral theorem", [],
     r'(StoneTheorem|OneParameterUnitaryGroup|KatoRellich|UnboundedOperator.*SelfAdjoint)',
     r"stone's theorem|kato.rellich|unbounded self-adjoint"),
    ('The essential spectrum, Weyl sequences, the HVZ theorem, wave operators', [],
     r'(EssentialSpectrum|WeylSequence|WeylCriterion|WaveOperator)', r'essential spectrum|hvz|wave operator'),
    ('The Pauli matrices, density matrices, the partial trace, quantum channels (Kraus, Stinespring), the Lindblad equation', [],
     r'(PauliMatri|PartialTrace|DensityMatrix|DensityOperator|Lindblad|Kraus|Stinespring)',
     r'pauli matrices|partial trace|density matri|lindblad'),
    ('Trace-class and Hilbert–Schmidt operators', [], r'(TraceClass|HilbertSchmidt|SchattenClass)', r'trace-class'),
    ('The Feshbach–Schur map with a spectral parameter, the Fermi golden rule, the renormalization group', [],
     r'(Feshbach|FermiGoldenRule|RenormalizationGroup)', r'fermi golden rule|renormalization group'),
    ('The adiabatic theorem, Berry phases, Chern numbers of line bundles', [],
     r'(Adiabatic|BerryPhase|ChernNumber)', r'adiabatic theorem|berry phase'),
    ('Fock space, creation and annihilation operators, the canonical commutation relations', [],
     r'(FockSpace|CreationAnnihilation|CanonicalCommutation|SecondQuantization)', r'fock space'),
    ('The Hartree, Hartree–Fock and Gross–Pitaevskii equations', [], r'(Hartree|GrossPitaevskii|NonlinearSchrodinger)',
     r'hartree|gross.pitaevskii'),
    ("The Trotter product formula, stationary phase, Laplace's method, the Feynman path integral", [],
     r'(Trotter|StationaryPhase|LaplaceMethod|PathIntegral|FeynmanKac|WienerMeasure)',
     r'trotter|stationary phase|path integral'),
    # the three collections of quantum examples (no pull request is known, 2026-12-29)
    ('Schrödinger operators with explicit potentials: Landau levels, periodic potentials (Bloch, Floquet), the Airy function', [],
     r'(SchrodingerOperator|LandauLevel|Floquet|AiryFunction|Airy)', r'schrödinger operators|landau level|bloch and floquet|airy'),
    # the introductory course (no pull request is known, 2026-12-30); all of it is proved in lean/SpaceLean/Intro*.lean
    ('Motions of the plane: their list with glide reflections, their finite groups, a rotation as three shears', [],
     r'(GlideReflection|PlaneIsometr|EuclideanGeometry/.*Classification|FrieseGroup|FriezeGroup|WallpaperGroup)',
     r'glide reflections|finite groups of motions|three shears'),
    ('Great circles as shortest curves, the spherical law of cosines, the distance of skew lines', [],
     r'(GreatCircle|SphericalGeometry|SphericalTriangle|SkewLines)', r'spherical law of cosines|great circles are|skew lines'),
    ('Row reduction: every matrix has an echelon form', [], r'(RowReduction|GaussElimination|GaussianElimination|Echelon/Exist)',
     r'row steps'),
    ("Conics and quadrics: their lists, focus and directrix; Sylvester's criterion by the corners", [],
     r'(ConicSection|Geometry/.*Conic|Quadric(Surface|Classification)|SylvesterCriterion|PrincipalMinor|LeadingMinor)',
     r'test by the corners|curves and surfaces of the second order|focus and directrix'),
    ("Analysis of one variable: L'Hôpital's rule for |g| → ∞, the osculating circle, the length of a curve as the integral of its speed, "
     'primitives of rational functions, separation of variables', [],
     r'(OsculatingCircle|PlaneCurve|ArcLength\w*(Integral|Deriv)|RationalPrimitive|RationalIntegral|SeparableODE|SeparationOfVariables)',
     r"l'hôpital's rule for|osculating circle|inscribed polygons|closed form for every rational function|separation of variables"),
    ("Riemann's rearrangement theorem, a continuous function without a derivative (Takagi), Dirichlet's integral", [],
     r'(Riemann\w*Rearrangement|Conditional\w*Rearrangement|Takagi|NowhereDifferentiable|DirichletIntegral|SincIntegral)',
     r"riemann's rearrangement|takagi's function|dirichlet's integral"),
    ('Metric spaces and differential equations: a solution on a whole interval under one Lipschitz constant, constants between two norms, '
     'a segment is not a square, a curve that fills a square', [],
     r'(PicardLindelof/Global|GlobalSolution|NormEquivalen|SpaceFilling|HilbertCurve|PeanoCurve|InvarianceOfD)',
     r'solution on a whole interval|constants between two norms|segment is not a square|segment onto the square'),
    ('Calculus of several variables: the Hessian test, regular level sets with their tangent spaces, Newton\'s method for smooth maps, '
     'multipliers for inequalities (Karush, Kuhn, Tucker)', [],
     r'(HessianTest|SecondDerivativeTest|Hessian|RegularLevelSet|RegularValue|NewtonMethod|NewtonRaphson|Kantorovich|KarushKuhnTucker|KKT)',
     r"hessian matrix|regular level set|newton's method for smooth|conditions that are inequalities"),
    ("Foliations, and Ehresmann's theorem that a proper submersion is a bundle", [],
     r'(Foliation|Foliated|EhresmannFibration|Fibration/Ehresmann|ProperSubmersion)',
     r'foliations|proper submersion is a bundle'),
    ("Integrals of several variables: cylindrical and spherical coordinates, volume along a flow, Newton's shell theorem", [],
     r'(SphericalCoord|CylindricalCoord|SphericalPolar|ShellTheorem|LiouvilleTheorem/Flow|FlowVolume)',
     r"cylindrical and spherical|volume (under|along) a flow|newton's theorem"),
    ('Vector analysis: the curl, surface integrals, the formulas of Green, Gauss and Stokes with a curved rim, the Laplacian in polar coordinates', [],
     r'(VectorCalculus|/Curl|SurfaceIntegral|GreenTheorem|GreensTheorem|StokesTheorem|PolarLaplacian)',
     r'the curl|integrals over surfaces|formulas of green|laplacian in polar'),
    ("Complex analysis: Laurent's series in a ring, the theorems of Casorati–Weierstrass and Picard, circles under the stereographic projection, "
     'the conjugate of a harmonic function', [],
     r'Analysis/Complex/.*(Laurent|Casorati|EssentialSing|Picard|Stereographic|HarmonicConjugate|ConjugateHarmonic)',
     r"laurent's|casorati|picard's theorems|circles under|conjugate function|harmonic conjugate"),
    ("Conformal maps: Riemann's mapping theorem, Rouché's theorem, the conformal bijections of the disc, Dirichlet's problem and Harnack's inequality", [33505],
     r'Analysis/Complex/.*(RiemannMapping|Rouche|ArgumentPrinciple|Biholomorph|Conformal\w*(Disc|Equiv)|Dirichlet|Harnack|CrossRatio|Moebius)',
     r"rouch|riemann's mapping|conformal bijections|dirichlet's problem"),
    ('Morse theory and minimal surfaces: the Morse lemma, the Morse inequalities, the second variation of area, '
     'the derivative of the real hyperbolic tangent', [],
     r'(MorseLemma|MorseTheory|MorseFunction|MorseInequal|MinimalSurface|SecondVariation|Trigonometric/.*Tanh)',
     r'morse lemma|morse inequalities|second variation of area|hyperbolic tangent'),
    ('Hydrostatics: buoyancy, the centre of buoyancy and the metacentre',
     [], r'(Hydrostatic|Buoyan|Metacent|Archimedes(Law|Principle))', r'hydrostatic|buoyancy|metacentre|metacenter'),
    ('Curves and surfaces of design: Bézier and B-spline curves, ruled and developable surfaces; water waves',
     [], r'(Bezier|BSpline|Casteljau|Developable|RuledSurface|WaterWave)', r'b[eé]zier|b-spline|developable|ruled surface|water waves'),
    ("Plane potential flow: Blasius' formula, the theorem of Kutta and Joukowski, the residue at infinity",
     [], r'(PotentialFlow|KuttaJoukowski|Joukowsk|Blasius|ResidueAtInfinity)', r'potential flow|kutta|joukowsk|blasius|residue at infinity'),
    ('Vortex filaments and the law of Biot and Savart; beams and the torsion of thin-walled tubes',
     [], r'(BiotSavart|VortexFilament|EulerBernoulli|BeamTheory|Torsion(Constant|OfTube)|PrincipalValue)', r'biot.savart|vortex filament|euler.bernoulli beam|lifting line|cauchy principal value'),
    ('Clebsch–Gordan coefficients and the Wigner–Eckart theorem; partial waves, the optical theorem and the Born series',
     [], r'(ClebschGordan|WignerEckart|PartialWave|OpticalTheorem|BornSeries|ScatteringAmplitude)', r'clebsch.gordan|wigner.eckart|partial wave|optical theorem|born series|scattering amplitude'),
]


def get(path):
    req = urllib.request.Request(f'{API}/{path}', headers={'Accept': 'application/vnd.github+json',
                                                           'User-Agent': 'space-mathlib-watch'})
    if os.environ.get('GITHUB_TOKEN'):
        req.add_header('Authorization', f"Bearer {os.environ['GITHUB_TOKEN']}")
    with urllib.request.urlopen(req, timeout=60) as resp:
        return json.load(resp)


def pr_state(number):
    try:
        pr = get(f'pulls/{number}')
    except Exception as exc:  # noqa: BLE001
        return f'#{number}: cannot read ({exc})', False
    if pr.get('merged_at'):
        return f"#{number} MERGED {pr['merged_at'][:10]} — {pr['title']}", True
    state = pr['state'] + (', draft' if pr.get('draft') else '')
    return f"#{number} {state}, updated {pr['updated_at'][:10]} — {pr['title']}", False


def box_claims():
    """lesson ("4.2 dg_covariant_riemann": its number in the reading order and its file) -> the text after
    'Not yet in Mathlib:' in its English 🔷 box."""
    claims = {}
    reg = load()
    for lesson in reg.lessons:
        page = ROOT / f'{lesson.stem}.html'
        block = re.search(r'data-lang="en">\n?(.*?)</script>', page.read_text(encoding='utf-8'), re.S)
        for line in (block.group(1) if block else '').split('\n'):
            if line.startswith('> 🔷') and 'Not yet in Mathlib:' in line:
                claims[f'{reg.lesson_no(lesson.stem)} {lesson.stem}'] = line.split('Not yet in Mathlib:', 1)[1].split('See the [Lean map]')[0].strip()
    return claims


def main():
    try:
        tree = get('git/trees/master?recursive=1')
        master = [t['path'] for t in tree['tree'] if t['path'].startswith('Mathlib/') and t['path'].endswith('.lean')]
    except Exception as exc:  # noqa: BLE001
        print(f'cannot read the Mathlib master tree: {exc}')
        master = []
    local = {str(p.relative_to(LOCAL.parent)) for p in LOCAL.rglob('*.lean')} if LOCAL.exists() else set()
    claims = box_claims()
    actions = 0
    for topic, prs, file_pat, claim_pat in WATCH:
        print(f'\n■ {topic}')
        for number in dict.fromkeys(prs):
            text, merged = pr_state(number)
            print(f'  PR {text}')
        on_master = [p for p in master if re.search(file_pat, p)]
        if not on_master:
            print('  master: nothing yet')
        for p in on_master:
            if p in local:
                print(f'  master and your lean/: {p}')
            else:
                print(f'  NEW on master, not in your lean/: {p}  → run lake update')
                actions += 1
        pages = [k for k, v in claims.items() if re.search(claim_pat, v, re.I)]
        print(f"  boxes saying 'not yet': {', '.join(pages) if pages else 'none'}")
        if on_master and pages:
            actions += 1
            print('  → recheck these boxes: Mathlib may now have it')
    print('\nNothing to do yet.' if actions == 0 else f'\n{actions} action(s): see the arrows above.')


if __name__ == '__main__':
    sys.exit(main())

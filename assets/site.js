/**
 * Differential Geometry with Physical Applications — shared page runtime.
 *
 * Single source of truth for: the registry (parts, chapters, lessons) & reading order, bilingual UI
 * strings (English / Serbian Cyrillic), page chrome (top bar, sidebar, table of
 * contents, prev/next), and Markdown + KaTeX rendering.
 *
 * Each page only declares <body data-page="file.html"> and its content as
 *   <script type="text/markdown" data-lang="en"> … </script>
 *   <script type="text/markdown" data-lang="sr"> … </script>   (optional)
 */
(function () {
    'use strict';

    /* ------------------------------------------------------------------ Registry */

    // The book: an introductory course, two parts with a bridge between them, then the appendices.
    const TIERS = [
        { id: 'intro', en: { label: 'Part Zero', title: 'The Introductory Course' }, sr: { label: 'Нулти део', title: 'Уводни курс' } },
        { id: 'spine', en: { label: 'Part One', title: 'The Mathematical Spine' }, sr: { label: 'Први део', title: 'Математичка кичма' } },
        { id: 'bridge', en: { label: 'The Bridge', title: 'From Mathematics to Physics' }, sr: { label: 'Мост', title: 'Од математике ка физици' } },
        { id: 'applications', en: { label: 'Part Two', title: 'Physical Applications' }, sr: { label: 'Други део', title: 'Физичке примене' } },
        { id: 'appendices', en: { label: 'Appendices', title: 'Lean and the Fields Medal' }, sr: { label: 'Додаци', title: 'Lean и Филдсова медаља' } }
    ];

    // Chapters in reading order. The chapters of the two parts are numbered in this order (1, 2, …);
    // the bridge and the appendices carry a letter instead, which numbers their lessons (B; A.1, A.2), and the
    // introductory course carries Roman numerals (I.1, III.2).
    // The home page gives each chapter the anchor #ch-<id>.
    const CHAPTERS = [
        { id: 'algebra', tier: 'intro', letter: { en: 'I', sr: 'I' }, en: 'Algebra and Linear Algebra', sr: 'Алгебра и линеарна алгебра' },
        { id: 'analysis-one', tier: 'intro', letter: { en: 'II', sr: 'II' }, en: 'Analysis 1: Functions of One Variable', sr: 'Анализа 1: функције једне променљиве' },
        { id: 'analysis-two', tier: 'intro', letter: { en: 'III', sr: 'III' }, en: 'Analysis 2: Functions of Several Variables', sr: 'Анализа 2: функције више променљивих' },
        { id: 'complex-analysis', tier: 'intro', letter: { en: 'IV', sr: 'IV' }, en: 'Complex Analysis', sr: 'Комплексна анализа' },
        { id: 'foundations', tier: 'spine', en: 'Foundations: Absolute Geometry from Mirrors', sr: 'Заснивање: апсолутна геометрија из огледала' },
        { id: 'curves-surfaces', tier: 'spine', en: 'Curves and Surfaces', sr: 'Криве и површи' },
        { id: 'topology', tier: 'spine', en: 'Topology, Dimension and Space-Filling Curves', sr: 'Топологија, димензија и криве које покривају површ' },
        { id: 'connections', tier: 'spine', en: 'Connections, Torsion and Curvature', sr: 'Конексије, торзија и кривина' },
        { id: 'models', tier: 'spine', en: 'The Exponential Map, the ε-Ball and Model Geometries', sr: 'Експоненцијално пресликавање, ε-лопта и моделске геометрије' },
        { id: 'projective-spinor', tier: 'spine', en: 'Projective, Complex and Spinor Geometry', sr: 'Пројективна, комплексна и спинорска геометрија' },
        { id: 'linear-systems', tier: 'spine', en: 'Linear Systems, Oscillations and Stability', sr: 'Линеарни системи, колебања и стабилност' },
        { id: 'fourier', tier: 'spine', en: 'Fourier Analysis and Transforms', sr: 'Фуријеова анализа и трансформације' },
        { id: 'logarithm-primes', tier: 'spine', en: 'The Logarithm, Primes and the Zeta Function', sr: 'Логаритам, прости бројеви и зета функција' },
        { id: 'toolkit', tier: 'spine', en: 'The Variational and Spectral Toolkit', sr: 'Варијациони и спектрални апарат' },
        { id: 'bridge', tier: 'bridge', letter: { en: 'B', sr: 'М' }, en: 'The Bridge', sr: 'Мост' },
        { id: 'mechanics', tier: 'applications', en: 'Classical Mechanics: Forces as Curvature', sr: 'Класична механика: силе као кривина' },
        { id: 'ships-wings', tier: 'applications', en: 'Ships and Wings: Buoyancy, Stability and Lift', sr: 'Бродови и крила: потисак, стабилитет и узгон' },
        { id: 'relativity', tier: 'applications', en: 'Special and General Relativity', sr: 'Специјална и општа релативност' },
        { id: 'quantum', tier: 'applications', en: 'Quantum Mechanics', sr: 'Квантна механика' },
        { id: 'fields', tier: 'applications', en: 'Fields, Gauge Forces and Quantum Gravity', sr: 'Поља, калибрационе силе и квантна гравитација' },
        { id: 'appendices', tier: 'appendices', letter: { en: 'A', sr: 'Д' }, en: 'Appendices', sr: 'Додаци' }
    ];

    // Lessons (one page each). The file name is the lesson's name; it carries no number. The reading
    // order (previous / next) is the order of CHAPTERS and, inside a chapter, the order of this list,
    // and every number a reader sees is computed from it: the lesson "4.2" is the second lesson of
    // chapter 4. `rps` lists the keys of the Reference Points a lesson states, in the order of the page
    // (tools/refpoints.py checks it against the pages); a Reference Point gets the number of its chapter
    // and its order among the Reference Points of that chapter. Markdown never contains such a number:
    //   [lesson](file.html)  →  "lesson 4.2"      [§](file.html)  →  "4.2"
    //   [RP](file.html#rp-key)  →  "RP 1.2"       "Reference Point {key} · Name" at the head of its block
    const LESSONS = [
        { file: 'index.html', chapter: null, emoji: '📖', hue: 265,
          en: 'Course Plan', sr: 'План курса',
          keys: { en: 'Who it is for · how to read · chapters', sr: 'Коме је намењен · како се чита · главе' } },
        // algebra
        { file: 'intro_map.html', chapter: 'algebra', emoji: '🎒', hue: 205,
          en: 'Map of the Introductory Course', sr: 'Мапа уводног курса',
          keys: { en: 'what the book assumes · prerequisites · self-test · where to begin · linear algebra · analysis · complex analysis · textbooks', sr: 'шта књига претпоставља · предзнање · тест · одакле почети · линеарна алгебра · анализа · комплексна анализа · уџбеници' } },
        { file: 'groups_rings_fields.html', chapter: 'algebra', emoji: '🎠', hue: 270,
          en: 'Groups, Rings and Fields: Symmetry and Arithmetic', sr: 'Групе, прстени и поља: симетрија и рачун',
          keys: { en: 'equivalence relation · quotient · well defined · group and subgroup · coset · Lagrange\'s theorem · dihedral group · permutation and sign · homomorphism and kernel · first isomorphism theorem · orbit and stabilizer · rotations of the cube · inverse modulo a prime · roots of unity', sr: 'релација еквиваленције · количник · добро дефинисано · група и подгрупа · косет · Лагранжева теорема · диедарска група · пермутација и знак · хомоморфизам и језгро · прва теорема о изоморфизму · орбита и стабилизатор · ротације коцке · инверз по простом модулу · корени јединице' } },
        { file: 'vectors_lines_planes.html', chapter: 'algebra', emoji: '🏹', hue: 200,
          en: 'Vectors, Lines and Planes: Geometry in Coordinates', sr: 'Вектори, праве и равни: геометрија у координатама',
          keys: { en: 'Cartesian coordinates · scalar product · Cauchy–Schwarz · Gram–Schmidt · Hermitian product · vector product · mixed product · determinant · tetrahedron · distance from a plane · skew lines · great circle · spherical law of cosines · Belgrade and New York', sr: 'Декартове координате · скаларни производ · Коши–Шварц · Грам–Шмит · ермитски производ · векторски производ · мешовити производ · детерминанта · тетраедар · растојање од равни · мимоилазне праве · велики круг · сферна косинусна теорема · Београд и Њујорк' } },
        { file: 'matrices_linear_maps_determinant.html', chapter: 'algebra', emoji: '📦', hue: 30,
          en: 'Matrices, Linear Maps and the Determinant', sr: 'Матрице, линеарна пресликавања и детерминанта',
          keys: { en: 'vector space · basis and dimension · linear map · matrix · kernel and image · rank and nullity · change of basis · trace and divergence · Gaussian elimination · linear equations · determinant · Cramer\'s rule · factor of volume · covector and dual basis', sr: 'векторски простор · база и димензија · линеарно пресликавање · матрица · језгро и слика · ранг и дефект · промена базе · траг и дивергенција · Гаусова елиминација · линеарне једначине · детерминанта · Крамерово правило · фактор запремине · ковектор и дуална база' } },
        { file: 'affine_maps_mirrors_shears.html', chapter: 'algebra', emoji: '🦋', hue: 325,
          en: 'Affine Maps: Mirrors, Rotations, Shears', sr: 'Афина пресликавања: огледала, ротације, смицања',
          keys: { en: 'affine map · mirror and reflection · rotation · shear · squeeze · translation · homogeneous coordinates · fixed point · three types by the trace · orbit · glide reflection · three mirrors · Galileo\'s transformation · Lorentz boost', sr: 'афино пресликавање · огледало и рефлексија · ротација · смицање · стискање · транслација · хомогене координате · непокретна тачка · три типа по трагу · орбита · клизајућа рефлексија · три огледала · Галилејева трансформација · Лоренцов буст' } },
        { file: 'eigenvalues_quadratic_forms_conics.html', chapter: 'algebra', emoji: '☄️', hue: 15,
          en: 'Eigenvalues, Quadratic Forms and Conics', sr: 'Сопствене вредности, квадратне форме и конике',
          keys: { en: 'eigenvalue and eigenvector · characteristic polynomial · diagonal form · symmetric matrix · quadratic form · principal axes · law of inertia, signature · positive definite · ellipse, hyperbola, parabola · focus, directrix, eccentricity · orbit, perihelion · quadric, hyperboloid, paraboloid · saddle, ruled surface · Gaussian curvature', sr: 'сопствена вредност и сопствени вектор · карактеристични полином · дијагонални облик · симетрична матрица · квадратна форма · главне осе · закон инерције, сигнатура · позитивно дефинитна форма · елипса, хипербола, парабола · жижа, директриса, ексцентрицитет · орбита, перихел · квадрика, хиперболоид, параболоид · седло, праволинијска површ · Гаусова кривина' } },
        // analysis-one
        { file: 'real_numbers_limits_continuity.html', chapter: 'analysis-one', emoji: '🐢', hue: 120,
          en: 'Real Numbers, Limits and Continuity', sr: 'Реални бројеви, лимеси и непрекидност',
          keys: { en: 'least upper bound, supremum · completeness of the real numbers · limit of a sequence · Cauchy sequence · nested intervals · Bolzano–Weierstrass theorem · arithmetic and geometric mean · number e · Heron\'s iteration, square root · continuity, epsilon and delta · sin x / x · symbols o and O · intermediate value theorem, bisection · uniform continuity', sr: 'супремум, горње ограничење · потпуност скупа реалних бројева · гранична вредност низа, лимес · Кошијев низ · угњеждени интервали · Болцано–Вајерштрасова теорема · аритметичка и геометријска средина · број e · Херонова итерација, квадратни корен · непрекидност, епсилон и делта · sin x / x · симболи o и O · теорема о међувредности, бисекција · равномерна непрекидност' } },
        { file: 'derivative_taylor_kinematics.html', chapter: 'analysis-one', emoji: '🚀', hue: 10,
          en: 'The Derivative, Taylor\'s Formula and Kinematics', sr: 'Извод, Тејлорова формула и кинематика',
          keys: { en: 'derivative · tangent line · chain rule · table of derivatives · mean value theorem · Rolle and Lagrange · L\'Hôpital\'s rule · Taylor\'s formula · convex function · maximum and minimum · velocity and acceleration · projectile · Kepler\'s second law · osculating circle', sr: 'извод · тангента · извод сложене функције · таблица извода · теорема о средњој вредности · Рол и Лагранж · Лопиталово правило · Тејлорова формула · конвексна функција · максимум и минимум · брзина и убрзање · коси хитац · други Кеплеров закон · оскулаторна кружница' } },
        { file: 'integral_rules_techniques.html', chapter: 'analysis-one', emoji: '🍉', hue: 345,
          en: 'The Integral: Rules and Techniques', sr: 'Интеграл: правила и технике',
          keys: { en: 'definite and indefinite integral · Riemann sum · improper integral · integral with a parameter · Newton–Leibniz formula, fundamental theorem of calculus · substitution · integration by parts · partial fractions · half-angle substitution, tan(x/2) · comparison test, absolute convergence · length of a curve · volume of revolution, torus · Kepler\'s third law · separation of variables', sr: 'одређени и неодређени интеграл · Риманова сума · несвојствени интеграл · интеграл са параметром · Њутн–Лајбницова формула, основна теорема анализе · смена променљиве · парцијална интеграција · парцијални разломци · смена tan(x/2) · критеријум поређења, апсолутна конвергенција · дужина криве · запремина обртног тела, торус · трећи Кеплеров закон · раздвајање променљивих' } },
        { file: 'series_uniform_convergence.html', chapter: 'analysis-one', emoji: '🪆', hue: 50,
          en: 'Series and Uniform Convergence', sr: 'Редови и равномерна конвергенција',
          keys: { en: 'series, sum of a series · geometric series · harmonic series · ratio test, root test · integral test · alternating series · absolute and conditional convergence · Riemann\'s rearrangement theorem · uniform convergence · Weierstrass M-test · power series, radius of convergence · Euler\'s formula · Leibniz and Machin, digits of pi · Takagi\'s function', sr: 'ред, збир реда · геометријски ред · хармонијски ред · критеријум количника (Даламбер), критеријум корена (Коши) · поређење са интегралом · алтернирајући ред · апсолутна и условна конвергенција · Риманова теорема о пермутацији реда · равномерна конвергенција · Вајерштрасов критеријум · степени ред, полупречник конвергенције · Ојлерова формула · Лајбниц и Мејчин, цифре броја пи · Такагијева функција' } },
        { file: 'integral_shortcuts_gauss_gamma_beta.html', chapter: 'analysis-one', emoji: '🔔', hue: 285,
          en: 'Shortcuts: Gauss, Gamma and Beta', sr: 'Пречице: Гаус, Гама и Бета',
          keys: { en: 'Gaussian integral · Gamma function · Beta function · differentiation under the integral sign · dominated convergence · Dirichlet\'s integral · symmetry of an integral · normal distribution · Stirling\'s formula · Wallis\'s product · volume of the unit ball · factorial · period of a pendulum · table of definite integrals', sr: 'Гаусов интеграл · гама-функција · бета-функција · диференцирање под знаком интеграла · доминантна конвергенција · Дирихлеов интеграл · симетрија интеграла · нормална расподела · Стирлингова формула · Волисов производ · запремина јединичне лопте · факторијел · период клатна · таблица одређених интеграла' } },
        // analysis-two
        { file: 'metric_spaces_compactness.html', chapter: 'analysis-two', emoji: '📏', hue: 165,
          en: 'Metric Spaces and Compactness', sr: 'Метрички простори и компактност',
          keys: { en: 'metric space, distance · city-block and maximum metric · open and closed sets, closure, boundary · continuity, preimage of an open set · Cauchy sequence, complete space · Banach fixed point theorem, contraction · Picard–Lindelöf theorem, Lipschitz condition · existence and uniqueness of solutions · compact set, open cover · Heine–Borel theorem · uniform continuity, nearest point · connected and path-connected sets · equivalence of norms', sr: 'метрички простор, растојање · метрика градских улица и метрика максимума · отворени и затворени скупови, затворење, руб · непрекидност, инверзна слика отвореног скупа · Кошијев низ, комплетан простор · Банахова теорема о непокретној тачки, контракција · Пикар–Линделефова теорема, Липшицов услов · постојање и јединственост решења · компактан скуп, отворени покривач · Хајне–Борелова теорема · равномерна непрекидност, најближа тачка · повезани и путно повезани скупови · еквивалентне норме' } },
        { file: 'differential_chain_rule_jacobian.html', chapter: 'analysis-two', emoji: '⛷️', hue: 225,
          en: 'The Differential, the Chain Rule and the Jacobian', sr: 'Диференцијал, извод сложене функције и јакобијан',
          keys: { en: 'partial derivative · differential · Jacobian matrix · Jacobian · chain rule · polar coordinates · gradient · level lines · mixed partial derivatives · Hessian · minimum, maximum, saddle · divergence · Laplacian · volume along a flow', sr: 'парцијални извод · диференцијал · Јакобијева матрица · јакобијан · извод сложене функције · поларне координате · градијент · линије нивоа · мешовити парцијални изводи · хесијан · минимум, максимум, седло · дивергенција · лапласијан · запремина дуж тока' } },
        { file: 'implicit_function_lagrange_multipliers.html', chapter: 'analysis-two', emoji: '🎚️', hue: 45,
          en: 'Implicit Functions and Lagrange\'s Multipliers', sr: 'Имплицитне функције и Лагранжеви множиоци',
          keys: { en: 'implicit function · inverse function theorem · Newton\'s method · folium of Descartes · level set · regular point · leaves and fibres · foliation · tangent space · determinant one and trace zero · skew matrices · Lagrange multipliers · extrema under conditions · largest product · Gibbs weights · maximum entropy', sr: 'имплицитна функција · теорема о инверзној функцији · Њутнов метод · Декартов лист · скуп нивоа · регуларна тачка · листови и влакна · фолијација · тангентни простор · детерминанта један и траг нула · кососиметричне матрице · Лагранжеви множиоци · условни екстремуми · највећи производ · Гибсове тежине · највећа ентропија' } },
        { file: 'multiple_integrals_change_of_variables.html', chapter: 'analysis-two', emoji: '🥧', hue: 80,
          en: 'Multiple Integrals and Change of Variables', sr: 'Вишеструки интеграли и смена променљивих',
          keys: { en: 'double integral · Fubini\'s theorem · order of integration · change of variables · Jacobian · polar coordinates · cylindrical coordinates · spherical coordinates · volume under a flow · Liouville\'s theorem · Beta and Gamma · centre of mass · moment of inertia · Newton\'s shell theorem', sr: 'двоструки интеграл · Фубинијева теорема · редослед интеграције · смена променљивих · јакобијан · поларне координате · цилиндричне координате · сферне координате · запремина дуж тока · Лиувилова теорема · бета-функција и гама-функција · центар масе · момент инерције · Њутнова теорема за љуску' } },
        { file: 'line_surface_integrals_green_stokes.html', chapter: 'analysis-two', emoji: '🌬️', hue: 190,
          en: 'Line and Surface Integrals: Green, Gauss, Stokes', sr: 'Криволинијски и површински интеграли: Грин, Гаус, Стокс',
          keys: { en: 'line integral · work · circulation · potential · curl · Green\'s formula · area of a polygon · element of area · surface integral · flux · Gauss–Ostrogradsky · divergence theorem · Stokes\'s formula · solid angle · Laplacian in polar coordinates · Schwarz\'s lantern', sr: 'криволинијски интеграл · рад · циркулација · потенцијал · ротор · Гринова формула · површина многоугла · елемент површине · површински интеграл · флукс · Гаус–Остроградски · теорема о дивергенцији · Стоксова формула · просторни угао · лапласијан у поларним координатама · Шварцов фењер' } },
        // complex-analysis
        { file: 'complex_numbers_holomorphic_functions.html', chapter: 'complex-analysis', emoji: '🧿', hue: 255,
          en: 'Complex Numbers and Holomorphic Functions', sr: 'Комплексни бројеви и холоморфне функције',
          keys: { en: 'complex numbers · argument · roots · stereographic projection · Riemann sphere · point at infinity · complex derivative · holomorphic function · Cauchy–Riemann conditions · conformal map · harmonic function · harmonic conjugate · Laplacian · inverse function', sr: 'комплексни бројеви · аргумент · корени · стереографска пројекција · Риманова сфера · бесконачно далека тачка · комплексни извод · холоморфна функција · Коши–Риманови услови · конформно пресликавање · хармонијска функција · хармонијски конјугована функција · лапласијан · инверзна функција' } },
        { file: 'cauchy_theorem_formula_series.html', chapter: 'complex-analysis', emoji: '🛟', hue: 205,
          en: 'Cauchy\'s Theorem, His Formula and Series', sr: 'Кошијева теорема, формула и редови',
          keys: { en: 'contour integral · Cauchy\'s theorem · deformation of the path · Morera\'s theorem · Cauchy\'s integral formula · mean value property · Taylor series · radius of convergence · Cauchy\'s inequalities · Liouville\'s theorem · fundamental theorem of algebra · uniqueness, identity theorem · analytic continuation · open mapping theorem · maximum modulus principle · Schwarz\'s lemma · removable singularity · pole · essential singularity · Casorati–Weierstrass · Laurent series', sr: 'интеграл дуж пута · Кошијева теорема · деформација пута · Морерина теорема · Кошијева интегрална формула · својство средње вредности · Тејлоров ред · полупречник конвергенције · Кошијеве неједнакости · Лиувилова теорема · основна теорема алгебре · јединственост · аналитичко продужење · отворено пресликавање · принцип максимума модула · Шварцова лема · отклоњив сингуларитет · пол · есенцијални сингуларитет · Казорати–Вајерштрас · Лоранов ред' } },
        { file: 'residues_contours.html', chapter: 'complex-analysis', emoji: '⭕', hue: 320,
          en: 'Residues & Contour Integrals', sr: 'Резидууми и контурни интеграли',
          keys: { en: 'Winding numbers · hyperbolic plane · poles in QM', sr: 'Бројеви намотаја · хиперболичка раван · полови у КМ' } },
        { file: 'conformal_maps_riemann_dirichlet.html', chapter: 'complex-analysis', emoji: '✈️', hue: 290,
          en: 'Conformal Maps, Riemann and Dirichlet', sr: 'Конформна пресликавања, Риман и Дирихле',
          keys: { en: 'inversion in a circle · Möbius map · cross-ratio · Cayley\'s map · motions of the disc · Schwarz–Pick · Joukowski\'s map · wing, lift, Kutta\'s rule · argument principle · Rouché\'s theorem · Riemann mapping theorem · simply connected · Carathéodory\'s theorem · Poisson kernel · Dirichlet problem · Harnack\'s inequality', sr: 'инверзија у кружници · Мебијусово пресликавање · дворазмера · Кејлијево пресликавање · кретања круга · Шварц–Пикова лема · пресликавање Жуковског · крило, узгон, Кутино правило · принцип аргумента · Рушеова теорема · Риманова теорема о пресликавању · просто повезан · Каратеодоријева теорема · Поасоново језгро · Дирихлеов проблем · Харнакова неједнакост' } },
        // foundations
        { file: 'ehg_map.html', chapter: 'foundations', emoji: '🏛️', hue: 215,
          en: 'Map of the Foundations (Lučić)', sr: 'Мапа заснивања (Лучић)',
          keys: { en: 'Zoran Lučić · 5 axiom groups · 35 sections', sr: 'Зоран Лучић · 5 група аксиома · 35 одељака' } },
        { file: 'ehg_order_topology.html', chapter: 'foundations', emoji: '📐', hue: 190,
          en: 'Incidence, Order & Polyhedral Topology', sr: 'Инциденција, распоред и топологија полиедара',
          keys: { en: 'Pasch · Euler genus · S² & RP² order breakdown', sr: 'Паш · Ојлеров род · пад распореда на S² и RP²' } },
        { file: 'ehg_congruence_pencils_bundles.html', chapter: 'foundations', rps: ['mirror-observable', 'two-mirrors'], emoji: '🪞', hue: 270,
          en: 'Congruence, Pencils & Bundles', sr: 'Подударност, праменови и снопови',
          keys: { en: 'Reflections · pencils & bundles · epicycles · higher dimensions', sr: 'Рефлексије · праменови и снопови · епицикли · више димензије' } },
        { file: 'ehg_continuity_legendre_parallel.html', chapter: 'foundations', emoji: '⚖️', hue: 40,
          en: 'Continuity, Legendre & 10 Parallel Postulates', sr: 'Непрекидност, Лежандр и 10 аксиома паралелности',
          keys: { en: 'Dedekind cuts · Saccheri · Playfair 10 equivalents · inversion', sr: 'Дедекиндови пресеци · Сакери · 10 лица Плејфера · инверзија' } },
        { file: 'ehg_hyperbolic_horosphere.html', chapter: 'foundations', rps: ['triangle-defect'], emoji: '🌌', hue: 245,
          en: 'Hyperbolic Space, Horosphere & Lobachevsky', sr: 'Хиперболички простор, орисфера и Лобачевски',
          keys: { en: 'Defect area · Euclidean horosphere · Π(x) · Poincaré models', sr: 'Површина из дефекта · еуклидска орисфера · Π(x) · Поенкареови модели' } },
        { file: 'ehg_epicycles_epispheres.html', chapter: 'foundations', rps: ['epicycle-curvature', 'three-epispheres'], emoji: '🪩', hue: 320,
          en: 'Curves & Surfaces from Mirrors', sr: 'Криве и површи из огледала',
          keys: { en: 'Epicycles · epispheres · constant curvature · tangent–chord law', sr: 'Епицикли · еписфере · константна кривина · закон тангенте и тетиве' } },
        { file: 'poincare_curves.html', chapter: 'foundations', rps: ['four-maps', 'determinant-one-motion'], emoji: '🔮', hue: 235,
          en: 'Poincaré Models: Four Maps', sr: 'Поенкареови модели: четири карте',
          keys: { en: 'Disc · half-plane · Klein · hyperboloid · SL(2, ℝ) · Escher', sr: 'Диск · полураван · Клајн · хиперболоид · SL(2, ℝ) · Ешер' } },
        // curves-surfaces
        { file: 'dg_map.html', chapter: 'curves-surfaces', emoji: '🗺️', hue: 170,
          en: 'Map of Curves & Surfaces (Pinkall & Gross)', sr: 'Мапа кривих и површи (Пинкал и Грос)',
          keys: { en: 'Pinkall & Gross · curves ↔ surfaces', sr: 'Пинкал и Грос · криве ↔ површи' } },
        { file: 'dg_curves_elastica.html', chapter: 'curves-surfaces', emoji: '🪢', hue: 25,
          en: 'Curves & Euler\'s Elastica', sr: 'Криве и Ојлерова еластика',
          keys: { en: 'Arclength · bending energy · pendulum equation', sr: 'Дужина лука · енергија савијања · једначина клатна' } },
        { file: 'dg_plane_curves.html', chapter: 'curves-surfaces', emoji: '🌀', hue: 210,
          en: 'Plane Curves & Winding Numbers', sr: 'Равне криве и број намотаја',
          keys: { en: 'Signed curvature · Whitney–Graustein', sr: 'Означена кривина · Витни–Граустајн' } },
        { file: 'dg_space_curves.html', chapter: 'curves-surfaces', emoji: '🧬', hue: 140,
          en: 'Space Curves & Vortex Filaments', sr: 'Просторне криве и вртложне нити',
          keys: { en: 'Parallel frames · torsion · filament flow', sr: 'Паралелни репери · торзија · ток вртложне нити' } },
        { file: 'dna_ribbons_linking.html', chapter: 'curves-surfaces', emoji: '🎀', hue: 95,
          en: 'DNA, Ribbons & Linking', sr: 'ДНК, траке и уланчавање',
          keys: { en: 'Linking number · twist · writhe · supercoiling', sr: 'Број уланчавања · увијање · завојитост · суперувијање' } },
        { file: 'dg_surfaces_curvature.html', chapter: 'curves-surfaces', rps: ['conformal-curvature'], emoji: '🌐', hue: 245,
          en: 'Surfaces & Curvature', sr: 'Површи и кривина',
          keys: { en: 'Metric · shape operator · Theorema Egregium', sr: 'Метрика · оператор облика · Theorema Egregium' } },
        { file: 'pursuit_geometry.html', chapter: 'curves-surfaces', emoji: '🐺', hue: 30,
          en: 'Tractrix, Pseudosphere & Pursuit', sr: 'Трактриса, псеудосфера и потера',
          keys: { en: 'Tractrix · pseudosphere · pursuit curves · horocycles · Clairaut · Jacobi fields', sr: 'Трактриса · псеудосфера · криве потере · орицикли · Клеро · Јакобијева поља' } },
        { file: 'dg_gauss_bonnet_closed.html', chapter: 'curves-surfaces', emoji: '🍩', hue: 330,
          en: 'Gauss–Bonnet & Closed Surfaces', sr: 'Гаус–Боне и затворене површи',
          keys: { en: 'Holonomy · genus · Boy\'s theorem', sr: 'Холономија · род · Бојева теорема' } },
        { file: 'gauss_bonnet.html', chapter: 'curves-surfaces', rps: ['gauss-bonnet-disc', 'gauss-bonnet-closed'], emoji: '🌶️', hue: 18,
          en: 'Gauss–Bonnet at Work: Area Is Defect', sr: 'Гаус–Боне на делу: површина је дефект',
          keys: { en: 'Area defect · spherical excess · ideal triangles · hyperbolic polygons · total curvature · Euler characteristic', sr: 'Дефект површине · сферни ексцес · идеални троуглови · хиперболички многоуглови · укупна кривина · Ојлерова карактеристика' } },
        { file: 'dg_variations_willmore.html', chapter: 'curves-surfaces', emoji: '🫧', hue: 285,
          en: 'Soap Films & Willmore Surfaces', sr: 'Опне од сапунице и Вилморове површи',
          keys: { en: 'Minimal surfaces · CMC · Willmore conjecture', sr: 'Минималне површи · CMC · Вилморова хипотеза' } },
        { file: 'discrete_geometry.html', chapter: 'curves-surfaces', emoji: '🔺', hue: 140,
          en: 'Discrete Differential Geometry', sr: 'Дискретна диференцијална геометрија',
          keys: { en: 'Angle defect · cotan Laplacian · circle packings', sr: 'Угаони дефект · котангенсни лапласијан · паковања кругова' } },
        // topology
        { file: 'topological_gluing.html', chapter: 'topology', rps: ['euler-gluing'], emoji: '🧵', hue: 55,
          en: 'Gluing & the Classification of Surfaces', sr: 'Лепљење и класификација површи',
          keys: { en: 'Quotients · connected sums · Euler characteristic · orientability · embeddings and immersions', sr: 'Количници · повезане суме · Ојлерова карактеристика · оријентабилност · утапања и имерзије' } },
        { file: 'map_coloring.html', chapter: 'topology', emoji: '🎨', hue: 340,
          en: 'Map Colouring & Heawood\'s Bound', sr: 'Бојење мапа и Хивудова граница',
          keys: { en: 'Euler\'s formula · five colours · Kempe chains · four-colour theorem · Heawood · seven colours on the torus', sr: 'Ојлерова формула · пет боја · Кемпеови ланци · теорема о четири боје · Хивуд · седам боја на торусу' } },
        { file: 'fractals.html', chapter: 'topology', rps: ['holder-dimension'], emoji: '❄️', hue: 150,
          en: 'Fractals & Dimension', sr: 'Фрактали и димензија',
          keys: { en: 'Cantor · Koch · Sierpiński · Hausdorff dimension · Moran\'s equation · Hölder maps · coastlines', sr: 'Кантор · Кох · Сјерпињски · Хаусдорфова димензија · Моранова једначина · Хелдерова пресликавања · обале' } },
        { file: 'mapping_sphere_s2.html', chapter: 'topology', rps: ['hilbert-curve'], emoji: '🌍', hue: 200,
          en: 'Mapping the Sphere & S2', sr: 'Мапирање сфере и S2',
          keys: { en: 'Mercator · Hilbert curve · Google S2 · H3', sr: 'Меркатор · Хилбертова крива · Google S2 · H3' } },
        // connections
        { file: 'manifolds_differential_forms.html', chapter: 'connections', rps: ['stokes'], emoji: '🪡', hue: 210,
          en: 'Manifolds and Differential Forms', sr: 'Многострукости и диференцијалне форме',
          keys: { en: 'Charts and atlases · tangent vectors · exterior derivative · Stokes · de Rham', sr: 'Карте и атласи · тангентни вектори · спољашњи извод · Стокс · де Рам' } },
        { file: 'dg_covariant_riemann.html', chapter: 'connections', emoji: '🔄', hue: 195,
          en: 'Covariant Derivative & Riemann Tensor', sr: 'Коваријантни извод и Риманов тензор',
          keys: { en: 'Christoffel symbols · torsion · parallel transport · Coriolis', sr: 'Кристофелови симболи · торзија · паралелни пренос · Кориолис' } },
        { file: 'mirrors_transport_lie_riemann.html', chapter: 'connections', rps: ['holonomy-curvature'], emoji: '🔁', hue: 155,
          en: 'Count the Mirrors: Transport & Curvature', sr: 'Пребројте огледала: пренос и кривина',
          keys: { en: 'One mirror · parity & momentum · transvections · holonomy · Foucault · magnetic translations · Lie dragging · Killing fields', sr: 'Једно огледало · парност и импулс · трансвекције · холономија · Фуко · магнетске транслације · Лијево превлачење · Килингова поља' } },
        { file: 'rotating_frames_torsion_crystals.html', chapter: 'connections', rps: ['torsion-loop'], emoji: '🌀', hue: 175,
          en: 'Rotating Frames, Torsion & Crystals', sr: 'Ротирајуће координате, торзија и кристали',
          keys: { en: 'Born disk · off-diagonal Riemann · Burgers circuit · disclinations', sr: 'Борнов диск · недијагонални Риман · Бургерсов циклус · дисклинације' } },
        { file: 'bundles_connection.html', chapter: 'connections', rps: ['small-loop'], emoji: '🌾', hue: 95,
          en: 'Bundles with a Connection', sr: 'Раслојења са конексијом',
          keys: { en: 'Fibre bundles · Möbius band · Hopf fibration · parallel transport · holonomy · curvature · gauge', sr: 'Раслојења · Мебијусова трака · Хопфово раслојење · паралелни пренос · холономија · кривина · калибрација' } },
        // models
        { file: 'ehg_exponential_map_curvatures.html', chapter: 'models', rps: ['jacobi-models', 'gauss-equation-sign'], emoji: '🧭', hue: 165,
          en: 'Exponential Map & Curvatures K ∈ {0, −1, +1}', sr: 'Експоненцијално пресликавање и K ∈ {0, −1, +1}',
          keys: { en: 'exp_p · Jacobi ODE · S² order vs hemisphere · Busemann', sr: 'exp_p · Јакобијева ЈДЈ · распоред на S² и хемисфери · Буземан' } },
        { file: 'local_curvature_quantum_gravity.html', chapter: 'models', emoji: '🔬', hue: 60,
          en: 'The ε-Ball: Local Curvature, Quantum & Gravity', sr: 'ε-лопта: локална кривина, кванти и гравитација',
          keys: { en: 'Normal coordinates · Bertrand–Puiseux · comparison theorems · equivalence principle · heat kernel · Hawking & Unruh', sr: 'Нормалне координате · Бертран–Пјизе · теореме поређења · принцип еквиваленције · топлотно језгро · Хокинг и Унру' } },
        { file: 'information_geometry.html', chapter: 'models', emoji: '🎲', hue: 300,
          en: 'Information Geometry: Fisher Metric & Limits of Measurement', sr: 'Информациона геометрија: Фишерова метрика и границе мерења',
          keys: { en: 'Fisher–Rao metric · hyperbolic Gaussians · Cramér–Rao · quantum Fisher information', sr: 'Фишер–Раова метрика · хиперболичке Гаусове расподеле · Крамер–Рао · квантна Фишерова информација' } },
        { file: 'thurston_geometries.html', chapter: 'models', emoji: '🎱', hue: 290,
          en: 'Thurston\'s Eight Geometries', sr: 'Терстонових осам геометрија',
          keys: { en: 'model geometry · stabilizer · Lie groups · Heisenberg group · Nil · Sol · frame method · torus bundles · hyperbolic dodecahedron · geometrization', sr: 'моделска геометрија · стабилизатор · Лијеве групе · Хајзенбергова група · Nil · Sol · метод репера · раслојења торуса · хиперболички додекаедар · геометризација' } },
        { file: 'perelman_poincare.html', chapter: 'models', rps: ['ricci-einstein'], emoji: '🔥', hue: 255,
          en: 'The Ricci Flow & the Poincaré Conjecture', sr: 'Ричијев ток и Поенкареова хипотеза',
          keys: { en: 'Ricci flow · Hamilton · Perelman · solitons · neck pinch · entropy · surgery · geometrization', sr: 'Ричијев ток · Хамилтон · Перелман · солитони · стезање врата · ентропија · хирургија · геометризација' } },
        { file: 'lorentzian_geometry.html', chapter: 'models', rps: ['longest-path'], emoji: '⏳', hue: 20,
          en: 'Lorentzian Geometry', sr: 'Лоренцова геометрија',
          keys: { en: 'Minkowski plane · light cone · reversed triangle inequality · boosts · de Sitter · Sylvester', sr: 'Раван Минковског · светлосни конус · обрнута неједнакост троугла · бустови · де Ситер · Силвестер' } },
        // projective-spinor
        { file: 'projective_geometry.html', chapter: 'projective-spinor', emoji: '🔭', hue: 35,
          en: 'Projective Geometry', sr: 'Пројективна геометрија',
          keys: { en: 'Desargues · cross-ratio · Klein model · quantum rays', sr: 'Дезарг · дворазмера · Клајнов модел · квантни зраци' } },
        { file: 'quaternions_octonions.html', chapter: 'projective-spinor', emoji: '🧊', hue: 185,
          en: 'Quaternions & Octonions', sr: 'Кватерниони и октониони',
          keys: { en: 'Rotations · spin · Hurwitz · Hopf · E8', sr: 'Ротације · спин · Хурвиц · Хопф · E8' } },
        { file: 'reflections_spin_quantum_jumps.html', chapter: 'projective-spinor', emoji: '🪞', hue: 285,
          en: 'Reflections, Spin & Quantum Jumps', sr: 'Рефлексије, спин и квантни скокови',
          keys: { en: 'Two mirrors · Pauli matrices · pencils of cycles · Grover · quantum trajectories', sr: 'Два огледала · Паулијеве матрице · праменови циклова · Гровер · квантне трајекторије' } },
        // linear-systems
        { file: 'normal_forms_jordan_schur.html', chapter: 'linear-systems', rps: ['spectral-theorem'], emoji: '🪜', hue: 215,
          en: 'Normal Forms: Diagonal, Triangular, Jordan', sr: 'Нормалне форме: дијагонална, троугаона, Жорданова',
          keys: { en: 'Schur · Jordan · spectral theorem · Petrov types', sr: 'Шур · Жордан · спектрална теорема · Петровљеви типови' } },
        { file: 'linear_systems_matrix_exponential.html', chapter: 'linear-systems', rps: ['exponential-solution'], emoji: '🌪️', hue: 190,
          en: 'Linear Systems and the Exponential of a Matrix', sr: 'Линеарни системи и експонент матрице',
          keys: { en: 'Matrix exponential · phase portraits · Liouville · Duhamel · stability', sr: 'Експонент матрице · фазни портрети · Лиувил · Дијамел · стабилност' } },
        { file: 'normal_modes_small_oscillations.html', chapter: 'linear-systems', rps: ['normal-modes'], emoji: '🎸', hue: 330,
          en: 'Small Oscillations and Normal Modes', sr: 'Мала колебања и нормални модови',
          keys: { en: 'Normal modes · small oscillations · Rayleigh quotient · coupled pendulums · chain of atoms · phonons · carbon dioxide · water · isotopes · zero-point energy · Born–Oppenheimer', sr: 'Нормални модови · мала колебања · Рејлијев количник · спрегнута клатна · ланац атома · фонони · угљен-диоксид · вода · изотопи · нулта енергија · Борн–Опенхајмер' } },
        { file: 'lyapunov_stability.html', chapter: 'linear-systems', rps: ['lyapunov-fence'], emoji: '🕰️', hue: 265,
          en: 'Lyapunov Stability', sr: 'Љапуновљева стабилност',
          keys: { en: 'Equilibrium · linearization · Lyapunov function · LaSalle · pendulum with friction · Lyapunov exponents', sr: 'Равнотежа · линеаризација · Љапуновљева функција · Ласал · клатно са трењем · Љапуновљеви експоненти' } },
        // fourier
        { file: 'fourier_series_transform.html', chapter: 'fourier', rps: ['plancherel'], emoji: '🌈', hue: 20,
          en: 'Fourier Series and the Fourier Transform', sr: 'Фуријеови редови и Фуријеова трансформација',
          keys: { en: 'Fourier series · Fourier transform · Parseval · Plancherel · Gibbs · Gaussian · uncertainty · heat equation · heat kernel · dispersion · Poisson summation · theta function · reciprocal lattice · isoperimetric inequality', sr: 'Фуријеов ред · Фуријеова трансформација · Парсевал · Планшерел · Гибс · Гаусова функција · неодређеност · једначина топлоте · језгро топлоте · дисперзија · Поасонова формула · тета функција · реципрочна решетка · изопериметријска неједнакост' } },
        { file: 'discrete_fourier_fft.html', chapter: 'fourier', emoji: '📶', hue: 205,
          en: 'The Discrete Fourier Transform, the FFT and Sampling', sr: 'Дискретна Фуријеова трансформација, FFT и одабирање',
          keys: { en: 'DFT · FFT · roots of unity · circulant matrices · sampling theorem · aliasing · Nyquist · leakage · Hann window · filters · moving average · Gauss sums · signal processing', sr: 'DFT · FFT · корени јединице · циркуларне матрице · теорема одабирања · преклапање спектра · Најквист · цурење спектра · Ханов прозор · филтри · покретни просек · Гаусове суме · обрада сигнала' } },
        { file: 'wavelets_time_scale.html', chapter: 'fourier', emoji: '〰️', hue: 285,
          en: 'Wavelets: Time and Scale', sr: 'Таласићи: време и скала',
          keys: { en: 'Wavelets · Haar · Gabor · multiresolution analysis · Daubechies · scaling function · continuous wavelet transform · Mexican hat · Hölder exponent · time–frequency', sr: 'Таласићи · Хар · Габор · вишерезолуцијска анализа · Добеши · функција скалирања · непрекидна таласићна трансформација · мексички шешир · Хелдеров експонент · време–фреквенција' } },
        { file: 'laplace_z_transforms.html', chapter: 'fourier', rps: ['resolvent-laplace'], emoji: '🎛️', hue: 175,
          en: 'The Laplace and Z Transforms', sr: 'Лапласова и Z-трансформација',
          keys: { en: 'Laplace transform · Z-transform · initial conditions · partial fractions · transfer function · poles · resolvent · Fibonacci · loan · difference equations', sr: 'Лапласова трансформација · Z-трансформација · почетни услови · парцијални разломци · преносна функција · полови · резолвента · Фибоначи · кредит · диференцне једначине' } },
        // logarithm-primes
        { file: 'logarithm_inverse_exponential.html', chapter: 'logarithm-primes', rps: ['winding-integral'], emoji: '🐚', hue: 35,
          en: 'The Logarithm: Undoing the Exponential', sr: 'Логаритам: експонент уназад',
          keys: { en: 'Natural logarithm · complex logarithm · winding number · residues · matrix logarithm', sr: 'Природни логаритам · комплексни логаритам · број намотаја · резидууми · логаритам матрице' } },
        { file: 'primes_logarithm_congruences.html', chapter: 'logarithm-primes', emoji: '🔢', hue: 150,
          en: 'Primes, the Logarithm and Congruences', sr: 'Прости бројеви, логаритам и конгруенције',
          keys: { en: 'Prime number theorem · Chebyshev · congruences · discrete logarithm · Dirichlet', sr: 'Теорема о простим бројевима · Чебишов · конгруенције · дискретни логаритам · Дирихле' } },
        { file: 'riemann_zeta.html', chapter: 'logarithm-primes', emoji: '🎼', hue: 265,
          en: 'Riemann Zeta Function', sr: 'Риманова зета функција',
          keys: { en: 'Primes · explicit formula · Selberg · Riemann hypothesis', sr: 'Прости бројеви · експлицитна формула · Селберг · Риманова хипотеза' } },
        // toolkit
        { file: 'qm_math_toolbox.html', chapter: 'toolkit', rps: ['moving-projection', 'euler-lagrange', 'liouville-symplectic', 'noether-momentum'], emoji: '🧮', hue: 300,
          en: 'The Mathematical Toolbox', sr: 'Математички алат',
          keys: { en: 'Operator theory · calculus of variations', sr: 'Теорија оператора · варијациони рачун' } },
        { file: 'energy_landscapes_morse.html', chapter: 'toolkit', emoji: '⛰️', hue: 25,
          en: 'Energy Landscapes & Morse Theory', sr: 'Енергетски пејзажи и Морсова теорија',
          keys: { en: 'Saddles · catenoid jump · Landau–Zener', sr: 'Седла · скок катеноида · Ландау–Зинер' } },
        // bridge
        { file: 'bridges_map.html', chapter: 'bridge', emoji: '🌉', hue: 210,
          en: 'The Bridge: From Mathematics to Physics', sr: 'Мост: од математике ка физици',
          keys: { en: 'How the two parts connect · recurring ideas · reading paths', sr: 'Како се два дела повезују · идеје које се понављају · путеви читања' } },
        // mechanics
        { file: 'lagrangian_mechanics_inertia.html', chapter: 'mechanics', emoji: '⚙️', hue: 65,
          en: 'Lagrangian Mechanics: Least Action, Symmetry & the Top', sr: 'Лагранжева механика: најмање дејство, симетрија и чигра',
          keys: { en: 'Action · Euler–Lagrange equations · stationary, not least · conjugate point · Noether\'s theorem · cyclic coordinate · double pendulum · normal modes · chaos · tensor of inertia · tennis racket · heavy top · precession · nutation · sleeping top', sr: 'Дејство · Ојлер–Лагранжеве једначине · стационарно, не најмање · конјугована тачка · теорема Еми Нетер · циклична координата · двоструко клатно · нормални модови · хаос · тензор инерције · тениски рекет · тешка чигра · прецесија · нутација · чигра која спава' } },
        { file: 'hamiltonian_quantum_transition.html', chapter: 'mechanics', emoji: '🌊', hue: 205,
          en: 'Hamiltonian Mechanics: Phase Space, Brackets & the Step to Quantum Mechanics', sr: 'Хамилтонова механика: фазни простор, заграде и корак ка квантној механици',
          keys: { en: 'Legendre transformation · Hamilton\'s equations · phase space · symplectic form · Liouville\'s theorem · non-squeezing · recurrence · Poisson brackets · Poisson\'s theorem · action and angle · Dirac\'s rule · canonical commutation relations · uncertainty relation · Stone–von Neumann · Groenewold · quantization', sr: 'Лежандрова трансформација · Хамилтонове једначине · фазни простор · симплектичка форма · Лиувилова теорема · теорема о нестискању · повратак · Поасонове заграде · Поасонова теорема · дејство и угао · Дираково правило · канонске комутационе релације · релација неодређености · Стоун–фон Нојман · Груневолд · квантизација' } },
        { file: 'force_fields_curvature_relativity.html', chapter: 'mechanics', emoji: '🪐', hue: 45,
          en: 'Force Fields as Curvature: Orbits, Focusing & Kaluza–Klein', sr: 'Поља сила као кривина: орбите, фокусирање и Калуца–Клајн',
          keys: { en: 'Jacobi–Maupertuis metric · Kepler\'s three signs · Levi-Civita squaring · fly-by deflection · Raychaudhuri focusing · Schwarzschild interior · optical metric · Gibbons–Werner · velocity space · rotating disk · Kaluza–Klein · Lorentz force', sr: 'Јакоби–Мопертуијева метрика · три Кеплерова знака · Леви-Чивитино квадрирање · скретање при пролету · Рајчаудуријево фокусирање · Шварцшилдово унутрашње решење · оптичка метрика · Гибонс–Вернер · простор брзина · ротирајући диск · Калуца–Клајн · Лоренцова сила' } },
        // ships and wings
        { file: 'buoyancy_metacentre_stability.html', chapter: 'ships-wings', emoji: '⛵', hue: 200,
          en: 'Buoyancy and the Metacentre: Why a Ship Stays Upright', sr: 'Потисак и метацентар: зашто брод стоји усправно',
          keys: { en: 'Archimedes\' law · Gauss–Ostrogradsky · centre of buoyancy · waterplane · transfer of the wedge · metacentre · metacentric height · righting arm · pontoon · catamaran · floating beam · trim · inclining experiment · hanging weight · free surface · bulkheads · rolling period · stiff and tender ship · Bouguer · Euler', sr: 'Архимедов закон · Гаус–Остроградски · тежиште истиснућа · водна линија · померање клина · метацентар · метацентарска висина · крак стабилитета · понтон · катамаран · греда која плови · трим · проба накретања · окачен терет · слободна површина · преграде · период ваљања · крут и мек брод · Буге · Ојлер · потисак · стабилитет брода' } },
        { file: 'ship_stability_curves_large_angles.html', chapter: 'ships-wings', emoji: '🚢', hue: 215,
          en: 'Stability at Large Angles: The Curves of Buoyancy, Flotation and Metacentres', sr: 'Стабилитет при већим угловима: F-крива, C-крива и M-крива',
          keys: { en: 'F-curve · C-curve · M-curve · evolute · true and apparent metacentre · righting arm · GZ curve · support function · wall-sided formula · Scribanti · circular frames · angle of vanishing stability · angle of loll · static and dynamic heel · equal areas · tangent from the origin · intact stability criteria · square beam', sr: 'F-крива · C-крива · M-крива · еволута · прави и привидни метацентар · крак стабилитета · потпорна функција · усправна ребра · Скрибанти · кружна ребра · опсег стабилитета · негативна метацентарска висина · статички и динамички нагиб · једнаке површине · тангента из координатног почетка · критеријуми стабилитета · квадратна греда' } },
        { file: 'hull_form_fair_lines_waves.html', chapter: 'ships-wings', emoji: '🛶', hue: 190,
          en: 'The Form of a Hull: Fair Lines, Plates That Unroll and the Waves of a Ship', sr: 'Облик трупа: глатке линије, развојне плоче и таласи брода',
          keys: { en: 'lines of a ship · waterline · frame · buttock · block and prismatic coefficient · fair line · comb of curvature · Bézier curve · Bernstein · de Casteljau · B-spline · NURBS · rational curve · batten · developable surface · ruled surface · strain of a plate · pressure across a streamline · deep-water waves · group velocity · Froude number · hull speed · Kelvin wedge · wake · wave resistance · bulbous bow', sr: 'линије брода · водна линија · ребро · уздужни пресек · коефицијент пуноће и финоће · глатка линија · чешаљ кривине · Безјеова крива · Бернштајн · де Кастељо · B-сплајн · NURBS · рационална крива · летва · развојна површ · праволинијска површ · деформација плоче · притисак попреко на струјницу · таласи на дубокој води · групна брзина · Фрудов број · брзина трупа · Келвинов клин · траг · отпор таласа · прамчани булб' } },
        { file: 'wing_section_circulation_lift.html', chapter: 'ships-wings', emoji: '🪁', hue: 205,
          en: 'The Wing Section: Circulation, Conformal Maps and Lift', sr: 'Пресек крила: циркулација, конформна пресликавања и узгон',
          keys: { en: 'airfoil · wing section · complex velocity · complex potential · streamline · circulation · stagnation point · Blasius formula · Kutta–Joukowski theorem · Kutta condition · trailing edge · Joukowski map · lift coefficient · angle of attack · camber · flat plate · quarter chord · aerodynamic centre · Kármán–Trefftz · Theodorsen · Magnus effect · d\'Alembert paradox · neutral point · static margin', sr: 'аеропрофил · пресек крила · комплексна брзина · комплексни потенцијал · струјница · циркулација · зауставна тачка · Блазијусова формула · теорема Куте и Жуковског · Кутин услов · излазна ивица · пресликавање Жуковског · коефицијент узгона · нападни угао · закривљеност · равна плоча · четвртина тетиве · аеродинамички центар · Карман–Трефц · Теодорсен · Магнусов ефекат · Даламберов парадокс · неутрална тачка · резерва стабилности' } },
        { file: 'wing_span_spar_torsion_box.html', chapter: 'ships-wings', emoji: '🦅', hue: 220,
          en: 'The Whole Wing: Span, Spar and Torsion Box', sr: 'Цело крило: размах, рамењача и торзиона кутија',
          keys: { en: 'finite wing · vortex filament · Helmholtz · horseshoe vortex · trailing vortices · downwash · induced drag · lifting line · Prandtl · Glauert integral · elliptic loading · aspect ratio · span · winglet · spar · shear force · bending moment · second moment of area · Young modulus · deflection · torsion box · shear flow · Bredt formulas · torsion constant · thin-walled tube · isoperimetric inequality', sr: 'коначно крило · вртложна нит · Хелмхолц · потковичасти вртлог · слободни вртлози · силазна брзина · индуковани отпор · носећа линија · Прантл · Глауертов интеграл · елиптична расподела · виткост · размах · винглет · рамењача · трансверзална сила · момент савијања · други момент површине · Јунгов модул · угиб · торзиона кутија · смичући ток · Бредтове формуле · торзиона константа · танкозидна цев · изопериметријска неједнакост' } },
        // relativity
        { file: 'hyperbolic_reflections_born_oppenheimer.html', chapter: 'relativity', emoji: '🌠', hue: 230,
          en: 'Hyperbolic Mirrors: Boosts, Quanta & Born–Oppenheimer', sr: 'Хиперболичка огледала: бустови, кванти и Борн–Опенхајмер',
          keys: { en: 'Lorentz boosts · Lobachevsky\'s angle · aberration · Wigner–Thomas rotation · fine structure · Bogoliubov · squeezing · Unruh · Kato\'s transport · conical intersections', sr: 'Лоренцови бустови · угао Лобачевског · аберација · Вигнер–Томасова ротација · фина структура · Богољубов · стискање · Унру · Катов пренос · конусни пресеци' } },
        { file: 'tensor_calculus_examples.html', chapter: 'relativity', emoji: '🎡', hue: 25,
          en: 'Tensor Calculus by Examples', sr: 'Тензорски рачун на примерима',
          keys: { en: 'Christoffel symbols · rotating cylindrical coordinates · centrifugal and Coriolis force · light cylinder · Rindler · geodesic equation · Riemann tensor · tidal matrix · Kretschmann · Friedmann · gravitational wave', sr: 'Кристофелови симболи · ротирајуће цилиндричне координате · центрифугална и Кориолисова сила · светлосни цилиндар · Риндлер · једначина геодезијских · Риманов тензор · плимска матрица · Кречман · Фридман · гравитациони талас' } },
        { file: 'schwarzschild_kerr_relativity.html', chapter: 'relativity', emoji: '🕳️', hue: 275,
          en: 'Schwarzschild & Kerr: Einstein\'s Equation, Orbits & Light', sr: 'Шварцшилд и Кер: Ајнштајнова једначина, орбите и светлост',
          keys: { en: 'Einstein\'s equation · Schwarzschild\'s solution · Birkhoff\'s theorem · horizon · Eddington–Finkelstein · effective potential · innermost stable orbit · perihelion of Mercury · Lindstedt–Poincaré · photon sphere · shadow · bending of light · tides · Kretschmann · Kerr\'s metric · ergosurface · frame dragging · Weyl scalar', sr: 'Ајнштајнова једначина · Шварцшилдово решење · Биркхофова теорема · хоризонт · Едингтон–Финкелстајн · ефективни потенцијал · последња стабилна орбита · Меркуров перихел · Линдстет–Поенкаре · фотонска сфера · сенка · скретање светлости · плима · Кречман · Керова метрика · ергоповрш · повлачење референтног система · Вајлов скалар' } },
        { file: 'pulsars_kerr_observables.html', chapter: 'relativity', emoji: '⚡', hue: 205,
          en: 'Pulsars & Kerr Observables', sr: 'Пулсари и Керове опсервабле',
          keys: { en: 'last stable orbit · energy given up · iron line · Liouville\'s theorem · pulsar timing · Shapiro delay · Hulse–Taylor pulsar · double pulsar · geodetic precession · Lense–Thirring · shadow of M87*', sr: 'последња стабилна орбита · предата енергија · линија гвожђа · Лиувилова теорема · тајминг пулсара · Шапирово кашњење · пулсар Халса и Тејлора · двоструки пулсар · геодетска прецесија · Ленсе–Тиринг · сенка M87*' } },
        // quantum
        { file: 'qm_map.html', chapter: 'quantum', emoji: '🗺️', hue: 200,
          en: 'Map of Quantum Mechanics (Gustafson & Sigal)', sr: 'Мапа квантне механике (Густафсон и Сигал)',
          keys: { en: 'Gustafson & Sigal · 27 chapters at a glance', sr: 'Густафсон и Сигал · 27 поглавља укратко' } },
        { file: 'qm_concepts.html', chapter: 'quantum', emoji: '🎯', hue: 345,
          en: 'The Concepts of Quantum Mechanics in Finite Dimension', sr: 'Појмови квантне механике у коначној димензији',
          keys: { en: 'state as a ray · Bloch sphere · observable · Born\'s rule · Robertson\'s inequality · unitary group · Larmor precession · Heisenberg\'s equation · Pauli matrices · tensor product · singlet · partial trace · density matrix · truncated ladder', sr: 'стање као зрак · Блохова сфера · опсервабла · Борново правило · Робертсонова неједнакост · унитарна група · Ларморова прецесија · Хајзенбергова једначина · Паулијеве матрице · тензорски производ · синглет · парцијални траг · матрица густине · одсечена лествица' } },
        { file: 'qm_foundations.html', chapter: 'quantum', emoji: '⚛️', hue: 220,
          en: 'Foundations: States & Dynamics', sr: 'Основе: стања и динамика',
          keys: { en: 'Hilbert space · self-adjointness · quantization', sr: 'Хилбертов простор · самоадјунгованост · квантизација' } },
        { file: 'qm_spectrum_scattering.html', chapter: 'quantum', emoji: '🎼', hue: 250,
          en: 'Spectrum, Bound States & Scattering', sr: 'Спектар, везана стања и расејање',
          keys: { en: 'Resolvent · min-max · wave operators', sr: 'Резолвента · минимакс · таласни оператори' } },
        { file: 'qm_examples_one_particle.html', chapter: 'quantum', emoji: '🚇', hue: 265,
          en: 'Quantum Mechanics by Examples: One Particle', sr: 'Квантна механика кроз примере: једна честица',
          keys: { en: 'solved examples · wave packet · quantum well · quantum dots · carbon monoxide · hydrogen and deuterium · trial function · deuteron · tunnelling · scanning tunnelling microscope · transmission resonance · Landau levels · quantum Hall effect · Aharonov–Bohm ring · Kronig–Penney comb · bands and gaps', sr: 'решени примери · таласни пакет · квантна јама · квантне тачке · угљен-моноксид · водоник и деутеријум · пробна функција · деутерон · тунеловање · скенирајући тунелски микроскоп · резонанција трансмисије · Ландауови нивои · квантни Холов ефекат · Ахаронов–Бомов прстен · чешаљ Кронига и Пенија · зоне и процепи' } },
        { file: 'qm_atoms_perturbation.html', chapter: 'quantum', emoji: '🔬', hue: 280,
          en: 'Atoms, Molecules & Feshbach–Schur', sr: 'Атоми, молекули и Фешбах–Шур',
          keys: { en: 'Essential spectrum · Schur complement · Zeeman effect', sr: 'Есенцијални спектар · Шуров комплемент · Земанов ефекат' } },
        { file: 'spin_orbit_coupling.html', chapter: 'quantum', emoji: '🧲', hue: 185,
          en: 'Spin–Orbit Coupling', sr: 'Спин–орбитна спрега',
          keys: { en: 'L·S · Thomas precession · Wigner rotation · fine structure of hydrogen · Dirac\'s formula · Darwin term · Lamb shift · sodium D lines · magic numbers', sr: 'L·S · Томасова прецесија · Вигнерова ротација · фина структура водоника · Диракова формула · Дарвинов члан · Лембов помак · D линије натријума · магични бројеви' } },
        { file: 'qm_examples_spin_scattering.html', chapter: 'quantum', emoji: '🪀', hue: 280,
          en: 'Quantum Mechanics by Examples: Spin, Angular Momentum and Scattering', sr: 'Квантна механика кроз примере: спин, момент импулса и расејање',
          keys: { en: 'solved examples · Stern–Gerlach · tilted analyser · spin one · vector model · cones · 21 cm line · hyperfine splitting · Landé factor · sodium D lines in a magnetic field · dipole selection rule · sudden approximation · tritium decay · Born approximation · Rutherford formula · hard sphere · partial waves · optical theorem · identical nuclei · Zettili', sr: 'решени примери · Штерн–Герлах · нагнут анализатор · спин један · векторски модел · конуси · линија од 21 cm · хиперфино цепање · Ландеов чинилац · D линије натријума у магнетном пољу · диполно изборно правило · нагла апроксимација · распад трицијума · Борнова апроксимација · Радерфордова формула · тврда сфера · парцијални таласи · оптичка теорема · идентична језгра · Zettili' } },
        { file: 'many_particle_born_oppenheimer.html', chapter: 'quantum', emoji: '⚗️', hue: 160,
          en: 'Many Particles & Born–Oppenheimer', sr: 'Више честица и Борн–Опенхајмер',
          keys: { en: 'identical particles · swaps as mirrors · Slater determinants · Pauli principle · molecular Hamiltonian · potential energy surface · hydrogen molecular ion · Ritz method · vibration and rotation · isotopes', sr: 'идентичне честице · замене као огледала · Слејтерове детерминанте · Паулијев принцип · хамилтонијан молекула · површ потенцијалне енергије · молекулски јон водоника · Рицов метод · вибрација и ротација · изотопи' } },
        { file: 'qm_born_oppenheimer_berry.html', chapter: 'quantum', emoji: '🧭', hue: 160,
          en: 'Born–Oppenheimer & Berry Phase', sr: 'Борн–Опенхајмер и Беријева фаза',
          keys: { en: 'Adiabatic theorem · gauge fields · Chern numbers', sr: 'Адијабатска теорема · калибрациона поља · Чернови бројеви' } },
        { file: 'qm_many_body_hvz.html', chapter: 'quantum', emoji: '🧩', hue: 130,
          en: 'Many-Body Systems & HVZ', sr: 'Системи више честица и HVZ',
          keys: { en: 'Clusters · thresholds · asymptotic completeness', sr: 'Кластери · прагови · асимптотска потпуност' } },
        { file: 'qm_mean_field_fock.html', chapter: 'quantum', emoji: '🫧', hue: 190,
          en: 'Mean Fields & Fock Space', sr: 'Средња поља и Фоков простор',
          keys: { en: 'Hartree–Fock · Gross–Pitaevskii · second quantization', sr: 'Хартри–Фок · Грос–Питајевски · друга квантизација' } },
        { file: 'qm_examples_atoms_many_body.html', chapter: 'quantum', emoji: '🔦', hue: 30,
          en: 'Quantum Mechanics by Examples: Atoms, Molecules and Many Bodies', sr: 'Квантна механика кроз примере: атоми, молекули и много тела',
          keys: { en: 'solved examples · helium · negative hydrogen ion · screening · Zeeman effect in sunspots · Stark effect · polarizability · natural line width · hydrogen chloride · deuterium chloride · Berry phase of a neutron · Bose–Einstein condensation · healing length · speed of sound · Fermi energy of copper', sr: 'решени примери · хелијум · негативни јон водоника · заклањање · Земанов ефекат у Сунчевим пегама · Штарков ефекат · поларизабилност · природна ширина линије · хлороводоник · Беријева фаза неутрона · Бозе–Ајнштајнова кондензација · дужина зацељења · брзина звука · Фермијева енергија бакра' } },
        { file: 'qm_paths_semiclassics.html', chapter: 'quantum', emoji: '🛤️', hue: 40,
          en: 'Path Integrals & Semiclassics', sr: 'Интеграли по путањама и семикласика',
          keys: { en: 'Trotter formula · stationary phase · resonances', sr: 'Тротерова формула · стационарна фаза · резонанције' } },
        { file: 'qm_statistics_open_systems.html', chapter: 'quantum', emoji: '🌡️', hue: 10,
          en: 'Quantum Statistics & Open Systems', sr: 'Квантна статистика и отворени системи',
          keys: { en: 'Density matrices · Gibbs states · Lindblad', sr: 'Матрице густине · Гибсова стања · Линдблад' } },
        { file: 'qm_examples_tunnelling_heat_light.html', chapter: 'quantum', emoji: '📡', hue: 140,
          en: 'Quantum Mechanics by Examples: Tunnelling, Heat, Qubits and Light', sr: 'Квантна механика кроз примере: тунеловање, топлота, кубити и светлост',
          keys: { en: 'solved examples · neutron above a mirror · Airy function · alpha decay · Gamow · half-life · Z boson · resonance width · superconducting qubit · nuclear magnetic resonance · black-body radiation · Wien · Stefan–Boltzmann · cosmic microwave background · decoherence · T1 and T2 · shot noise · spontaneous emission · Lamb shift', sr: 'решени примери · неутрон изнад огледала · Еријева функција · алфа-распад · Гамов · време полураспада · Z бозон · ширина резонанције · суперпроводни кубит · нуклеарна магнетна резонанца · зрачење црног тела · Вин · Штефан–Болцман · космичко микроталасно позадинско зрачење · декохеренција · T1 и T2 · шум сачме · спонтана емисија · Лембов помак' } },
        // fields
        { file: 'qm_photons_qed_rg.html', chapter: 'fields', emoji: '💡', hue: 55,
          en: 'Photons, QED & Renormalization', sr: 'Фотони, QED и ренормализација',
          keys: { en: 'Field quantization · Pauli–Fierz · renormalization group', sr: 'Квантизација поља · Паули–Фирц · ренормализациона група' } },
        { file: 'torsion_defects_strong_sources.html', chapter: 'fields', emoji: '🔩', hue: 5,
          en: 'Torsion: Defects, Spacetime & Strong Sources', sr: 'Торзија: дефекти, простор-време и јаки извори',
          keys: { en: 'Volterra defects · Burgers vector · disclination dipoles · teleparallel gravity · Einstein–Cartan · cosmic strings · Wilson loops · confinement', sr: 'Волтерини дефекти · Бургерсов вектор · диполи дисклинација · телепаралелна гравитација · Ајнштајн–Картан · космичке струне · Вилсонове петље · заточење' } },
        { file: 'quantum_first_mirrors_fields_gravity.html', chapter: 'fields', emoji: '💎', hue: 180,
          en: 'Quantum-First Geometry: Mirrors, Fields & Gravity', sr: 'Квантно заснована геометрија: огледала, поља и гравитација',
          keys: { en: 'commuting mirrors · codimension ladder · hinges · Regge calculus · ε-ball · normal coordinates · vacuum tides · Bisognano–Wichmann · Weyl group · Wilson loops · Planck length · Connes\'s distance', sr: 'огледала која комутирају · лествица кодимензија · шарке · Ређеов рачун · ε-лопта · нормалне координате · вакуумске плиме · Бизоњано–Вихман · Вајлова група · Вилсонове петље · Планкова дужина · Коново растојање' } },
        { file: 'string_theory_dimensions.html', chapter: 'fields', emoji: '🎻', hue: 305,
          en: 'String Theory & Dimensions', sr: 'Теорија струна и димензије',
          keys: { en: '26D & 10D · zero-point energy · graviton · T-duality · winding · Calabi–Yau · quintic · mirror symmetry · M-theory', sr: '26D и 10D · енергија нулте тачке · гравитон · Т-дуалност · намотаји · Калаби–Јау · квинтика · огледалска симетрија · М-теорија' } },
        // appendices
        { file: 'lean_concept_map.html', chapter: 'appendices', emoji: '🔷', hue: 250,
          en: 'Lean: A Map of Concepts', sr: 'Lean: мапа појмова',
          keys: { en: 'Proof assistant · Mathlib · concept graph', sr: 'Доказивач теорема · Mathlib · граф појмова' } },
        { file: 'fields_medal_laureates.html', chapter: 'appendices', emoji: '🏅', hue: 75,
          en: 'Fields Medal Laureates', sr: 'Добитници Филдсове медаље',
          keys: { en: 'the rule · Archimedes · all laureates 1936–2026 · Plateau · exotic spheres · Jones polynomial · moduli · sphere packing · Kakeya · index theorem', sr: 'правило · Архимед · сви добитници 1936–2026 · Плато · егзотичне сфере · Џоунсов полином · модули · паковање сфера · Какеја · теорема о индексу' } }
    ];

    // Derived from the registry: chapter numbers, the lessons of a chapter, the reading order, the numbers
    // of the lessons and of the Reference Points.
    const NUMBERED_TIERS = { spine: true, applications: true };
    let chapterCount = 0;
    CHAPTERS.forEach((ch) => { ch.n = NUMBERED_TIERS[ch.tier] ? ++chapterCount : null; });
    // What a chapter shows as its number: 1–11, or the Roman numeral of the introductory course; null for the rest.
    const chapterNo = (ch) => ch.n || (ch.tier === 'intro' ? ch.letter[lang] : null);
    const lessonsOf = (ch) => LESSONS.filter((l) => l.chapter === ch.id);
    const ORDER = [LESSONS[0]].concat(...CHAPTERS.map(lessonsOf));
    const BY_FILE = {};       // file → lesson
    const LESSON_NO = {};     // file → { en, sr }: "4.2"; for a chapter with a letter "A.1" / "Д.1", or the bare letter if it has one lesson
    const RP = {};            // key of a Reference Point → { no: "1.2", file }
    LESSONS.forEach((l) => { BY_FILE[l.file] = l; });
    CHAPTERS.forEach((ch) => {
        const mine = lessonsOf(ch);
        let k = 0;
        mine.forEach((l, i) => {
            const no = (prefix) => (ch.n || ch.tier === 'intro' || mine.length > 1 ? `${prefix}.${i + 1}` : prefix);
            LESSON_NO[l.file] = ch.n ? { en: no(ch.n), sr: no(ch.n) } : { en: no(ch.letter.en), sr: no(ch.letter.sr) };
            (l.rps || []).forEach((key) => { RP[key] = { no: `${ch.n}.${++k}`, file: l.file }; });
        });
    });
    /** The number of a lesson in the language `lg`: '' for the course plan, which has none. */
    const lessonNo = (l, lg) => (LESSON_NO[l.file] ? LESSON_NO[l.file][lg] : '');

    /* ------------------------------------------------------------------ UI strings */

    const I18N = {
        en: {
            htmlLang: 'en',
            site: 'Differential Geometry with Physical Applications',
            tagline: 'A bilingual textbook for students of mathematics: a spine of pure geometry, checked by Lean where it can be, and the physics that rests on it.',
            skip: 'Skip to content',
            menu: 'Open the table of contents',
            langGroup: 'Language',
            filter: 'Filter lessons…',
            noMatch: 'No lessons match.',
            contents: 'Table of contents',
            onThisPage: 'On this page',
            prev: 'Previous',
            next: 'Next',
            readTime: (n) => `${n} min read`,
            sections: (n) => `${n} sections`,
            startReading: 'Start reading',
            masterPlan: 'Read the course plan',
            statLessons: (n) => `<b>${n}</b> lessons`,
            statChapters: (n) => `<b>${n}</b> chapters`,
            statLangs: '<b>English</b> · <b lang="sr-Cyrl">Српски</b>',
            lessonCount: (n) => (n === 1 ? '1 lesson' : `${n} lessons`),
            chapterLabel: (n) => `Chapter ${n}`,
            lessonNo: (no) => `lesson ${no}`,
            missing: 'This lesson has not been translated into Serbian yet — showing the English original.',
            copied: 'Link copied',
            copyLink: 'Copy link to this section',
            toTop: 'Back to top',
            footer: 'Generated by Antigravity • Rendered with KaTeX & Marked',
            footerLang: 'Also available in Serbian (Cyrillic)'
        },
        sr: {
            htmlLang: 'sr-Cyrl',
            site: 'Диференцијална геометрија са физичким применама',
            tagline: 'Двојезични уџбеник за студенте математике: кичма од чисте геометрије, проверена у Lean-у где је то могуће, и физика која се на њу ослања.',
            skip: 'Пређи на садржај',
            menu: 'Отвори садржај',
            langGroup: 'Језик',
            filter: 'Претражи лекције…',
            noMatch: 'Нема лекција које одговарају.',
            contents: 'Садржај',
            onThisPage: 'На овој страни',
            prev: 'Претходно',
            next: 'Следеће',
            readTime: (n) => `${n} мин читања`,
            sections: (n) => `${n} ${plural(n, 'одељак', 'одељка', 'одељака')}`,
            startReading: 'Почни читање',
            masterPlan: 'Погледај план курса',
            statLessons: (n) => `<b>${n}</b> ${plural(n, 'лекција', 'лекције', 'лекција')}`,
            statChapters: (n) => `<b>${n}</b> ${plural(n, 'глава', 'главе', 'глава')}`,
            statLangs: '<b lang="en">English</b> · <b>српски</b>',
            lessonCount: (n) => `${n} ${plural(n, 'лекција', 'лекције', 'лекција')}`,
            chapterLabel: (n) => `Глава ${n}`,
            lessonNo: (no) => `лекција ${no}`,
            missing: 'Ова лекција још није преведена на српски — приказује се оригинал на енглеском.',
            copied: 'Линк је копиран',
            copyLink: 'Копирај линк до овог одељка',
            toTop: 'Назад на врх',
            footer: 'Генерисао Antigravity • Приказ: KaTeX и Marked',
            footerLang: 'Доступно и на енглеском'
        }
    };

    function plural(n, one, few, many) {
        const m10 = n % 10, m100 = n % 100;
        if (m10 === 1 && m100 !== 11) return one;
        if (m10 >= 2 && m10 <= 4 && (m100 < 12 || m100 > 14)) return few;
        return many;
    }

    /* ------------------------------------------------------------------ Icons */

    const ICON = {
        menu: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round"><path d="M4 7h16M4 12h16M4 17h10"/></svg>',
        search: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round"><circle cx="11" cy="11" r="6.5"/><path d="m16 16 4 4"/></svg>',
        link: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round"><path d="M10 14a4.5 4.5 0 0 0 6.4 0l3-3a4.5 4.5 0 0 0-6.4-6.4l-1 1"/><path d="M14 10a4.5 4.5 0 0 0-6.4 0l-3 3a4.5 4.5 0 0 0 6.4 6.4l1-1"/></svg>',
        left: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M19 12H5m6-6-6 6 6 6"/></svg>',
        right: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M5 12h14m-6-6 6 6-6 6"/></svg>',
        down: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M12 5v14m-6-6 6 6 6-6"/></svg>',
        up: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M12 19V5m-6 6 6-6 6 6"/></svg>',
        clock: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round"><circle cx="12" cy="12" r="8.5"/><path d="M12 7.5V12l3 2"/></svg>',
        list: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round"><path d="M9 6h11M9 12h11M9 18h11M4.5 6h.01M4.5 12h.01M4.5 18h.01"/></svg>',
        info: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round"><circle cx="12" cy="12" r="9"/><path d="M12 11v5M12 8h.01"/></svg>',
        page: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M6 3h9l4 4v14H6z"/><path d="M14 3v5h5"/></svg>'
    };

    /** Poincaré-disk mark: boundary circle + hyperbolic geodesics (arcs orthogonal to the boundary). */
    function diskSVG(className, geodesics) {
        const c = 50, R = 46;
        const pt = (a) => [c + R * Math.cos(a), c + R * Math.sin(a)];
        let paths = '';
        geodesics.forEach(([a0, a1, op, w]) => {
            const a = (a0 * Math.PI) / 180, b = (a1 * Math.PI) / 180;
            const half = (b - a) / 2;
            const r = R * Math.tan(half);
            const [x0, y0] = pt(a), [x1, y1] = pt(b);
            paths += `<path d="M${x0.toFixed(2)} ${y0.toFixed(2)}A${r.toFixed(2)} ${r.toFixed(2)} 0 0 0 ${x1.toFixed(2)} ${y1.toFixed(2)}" stroke-opacity="${op}" stroke-width="${w}"/>`;
        });
        return `<svg class="${className}" viewBox="0 0 100 100" fill="none" stroke="currentColor" stroke-linecap="round" aria-hidden="true">` +
            `<circle cx="50" cy="50" r="46" stroke-width="${geodesics.length > 6 ? 0.9 : 6}" stroke-opacity="${geodesics.length > 6 ? 0.55 : 1}"/>${paths}</svg>`;
    }

    const BRAND_MARK = diskSVG('brand-mark', [[200, 320, 1, 5], [-30, 100, 1, 5], [110, 190, 0.55, 5]]);

    function heroArt() {
        const g = [];
        for (let k = 0; k < 12; k++) {
            const a = k * 30;
            g.push([a, a + 150, 0.5, 0.7]);
            g.push([a + 15, a + 75, 0.85, 0.9]);
        }
        for (let k = 0; k < 6; k++) g.push([k * 60 + 5, k * 60 + 35, 1, 1.1]);
        return diskSVG('hero-art', g);
    }

    /* ------------------------------------------------------------------ State */

    const body = document.body;
    const pageFile = body.dataset.page || location.pathname.split('/').pop() || 'index.html';
    const lessonIndex = Math.max(0, ORDER.findIndex((l) => l.file === pageFile));
    const lesson = ORDER[lessonIndex];
    const lessonChapter = CHAPTERS.find((ch) => ch.id === lesson.chapter) || null;
    const isHome = lesson.file === 'index.html';

    const sources = {};
    document.querySelectorAll('script[type="text/markdown"]').forEach((el) => {
        const lang = el.dataset.lang || 'en';
        sources[lang] = el.textContent.replace(/^\n/, '').replace(/\s+$/, '');
    });

    const STORAGE_KEY = 'gft-lang';
    const REGION_ZONES = ['Europe/Belgrade', 'Europe/Podgorica', 'Europe/Sarajevo', 'Europe/Zagreb',
        'Europe/Skopje', 'Europe/Ljubljana'];
    let lang = detectLanguage();

    function detectLanguage() {
        const q = new URLSearchParams(location.search).get('lang');
        if (q === 'en' || q === 'sr') return q;
        try {
            const s = localStorage.getItem(STORAGE_KEY);
            if (s === 'en' || s === 'sr') return s;
        } catch (e) { /* storage unavailable */ }
        // A first visit: Serbian for a browser that asks for Serbian, Croatian, Bosnian or Montenegrin, and for
        // a device in a time zone of the region; English otherwise.
        const nav = (navigator.languages || [navigator.language || '']).join(',').toLowerCase();
        if (/(^|,)(sr|hr|bs|cnr|sh)\b/.test(nav)) return 'sr';
        let zone = '';
        try { zone = Intl.DateTimeFormat().resolvedOptions().timeZone || ''; } catch (e) { /* no Intl */ }
        return REGION_ZONES.includes(zone) ? 'sr' : 'en';
    }

    const t = () => I18N[lang];
    const label = (c) => c[lang] || c.en;
    const hrefFor = (c) => `${c.file}?lang=${lang}`;
    const escapeHtml = (s) => String(s).replace(/[&<>"']/g, (ch) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[ch]));

    /* ------------------------------------------------------------------ Markdown + math */

    /**
     * Pull $…$ and $$…$$ out before Markdown parsing so that Markdown escapes
     * (\{ \, \\ …) and emphasis rules (_ *) can't corrupt the LaTeX.
     */
    function splitMath(md) {
        const math = [];
        let text = '';
        let i = 0;
        const n = md.length;
        const token = () => `${math.length - 1}`;
        while (i < n) {
            const atLineStart = i === 0 || md[i - 1] === '\n';
            if (atLineStart && (md.startsWith('```', i) || md.startsWith('~~~', i))) {
                const fence = md.slice(i, i + 3);
                const close = md.indexOf('\n' + fence, i + 3);
                let end = close === -1 ? n : md.indexOf('\n', close + 1);
                if (end === -1) end = n;
                text += md.slice(i, end);
                i = end;
                continue;
            }
            const c = md[i];
            if (c === '\\' && md[i + 1] === '$') { text += '\\$'; i += 2; continue; }
            if (c === '`') {
                let j = i;
                while (md[j] === '`') j++;
                const ticks = md.slice(i, j);
                const close = md.indexOf(ticks, j);
                if (close !== -1) { text += md.slice(i, close + ticks.length); i = close + ticks.length; continue; }
                text += ticks; i = j; continue;
            }
            if (c === '$' && md[i + 1] === '$') {
                const close = md.indexOf('$$', i + 2);
                if (close !== -1) {
                    math.push({ tex: md.slice(i + 2, close), display: true });
                    text += token();
                    i = close + 2;
                    continue;
                }
            }
            if (c === '$' && i + 1 < n && !/\s/.test(md[i + 1])) {
                let k = i + 1;
                let found = -1;
                while (k < n && md[k] !== '\n') {
                    if (md[k] === '\\') { k += 2; continue; }
                    if (md[k] === '$') {
                        if (!/\s/.test(md[k - 1]) && !/\d/.test(md[k + 1] || '')) found = k;
                        break;
                    }
                    k++;
                }
                if (found !== -1) {
                    math.push({ tex: md.slice(i + 1, found), display: false });
                    text += token();
                    i = found + 1;
                    continue;
                }
            }
            text += c;
            i++;
        }
        return { text, math };
    }

    const texCache = new Map();
    function renderTex(m) {
        const key = (m.display ? 'D' : 'I') + m.tex;
        if (texCache.has(key)) return texCache.get(key);
        let html;
        if (window.katex) {
            try {
                html = window.katex.renderToString(m.tex, { displayMode: m.display, throwOnError: false, strict: 'ignore' })
                    // KaTeX 0.16.x emits "z\nMM…" for tall \lfloor paths; browsers reject the duplicated M.
                    .replace(/d='([^']*)'/g, (all, d) => `d='${d.replace(/MM/g, 'M')}'`);
            } catch (e) {
                html = `<code class="math-error">${escapeHtml(m.tex)}</code>`;
            }
        } else {
            html = `<code>${escapeHtml((m.display ? '$$' : '$') + m.tex + (m.display ? '$$' : '$'))}</code>`;
        }
        texCache.set(key, html);
        return html;
    }

    function markdownToHtml(md) {
        // Inline <svg> diagrams contain blank lines, which end a raw-HTML block in
        // Markdown and spill the rest of the drawing out as paragraphs. Park them.
        const svgs = [];
        const withoutSvg = md.replace(/<svg\b[\s\S]*?<\/svg>/g, (svg) => {
            svgs.push(svg);
            return `${svgs.length - 1}`;
        });
        const { text, math } = splitMath(withoutSvg);
        let html;
        if (window.marked && typeof window.marked.parse === 'function') {
            html = window.marked.parse(text, { gfm: true });
        } else {
            html = `<pre>${escapeHtml(text)}</pre>`;
        }
        return html
            // An inline formula keeps the punctuation that touches it: no line begins with its comma or ends with its bracket.
            // KaTeX lets a formula break between its parts (.base); inside .keep each of these places gets a <wbr>.
            .replace(/([(\[„“«]*)(\d+)([.,;:!?)\]…”“»-]*)/g, (_, open, idx, close) => {
                const m = math[+idx];
                const tex = renderTex(m);
                if (m.display || !(open || close)) return open + tex + close;
                return `<span class="keep">${open}${tex.replace(/<\/span><span class="base">/g, '</span><wbr><span class="base">')}${close}</span>`;
            })
            .replace(/(\d+)/g, (_, idx) => svgs[+idx]);
    }

    /** Post-process rendered HTML: ids, anchors, tables, figures, callouts. */
    function enhance(root) {
        let h2 = 0, h3 = 0;
        root.querySelectorAll('h1, h2, h3').forEach((h) => {
            if (h.tagName === 'H2') { h2++; h3 = 0; h.id = `section-${h2}`; }
            else if (h.tagName === 'H3') { h3++; h.id = `section-${h2}-${h3}`; }
            else return;
            const btn = document.createElement('button');
            btn.type = 'button';
            btn.className = 'anchor';
            btn.setAttribute('aria-label', t().copyLink);
            btn.innerHTML = ICON.link;
            btn.addEventListener('click', () => copySectionLink(h.id));
            h.prepend(btn);
        });

        root.querySelectorAll('table').forEach((table) => {
            const wrap = document.createElement('div');
            wrap.className = 'table-wrap';
            table.replaceWith(wrap);
            wrap.appendChild(table);
            table.querySelectorAll('td code').forEach(allowNameBreaks);
        });

        root.querySelectorAll('svg').forEach((svg) => {
            const parent = svg.parentElement;
            if (parent && parent !== root && parent.tagName === 'DIV') parent.classList.add('figure');
            svg.setAttribute('role', 'img');
        });

        root.querySelectorAll('pre').forEach((pre) => pre.setAttribute('tabindex', '0'));

        root.querySelectorAll('blockquote').forEach((bq) => {
            const first = bq.firstElementChild;
            const lead = first && first.tagName === 'P' ? first.textContent : '';
            if (lead && /^\s*[“"„]/.test(lead) && bq.children.length === 1) {
                bq.classList.add('quote');
            }
            // Reference Points: "⚓ Reference Point {two-mirrors} · …" (Serbian "⚓ Ослонац {two-mirrors} · …")
            // gets its number in place of the key and the anchor #rp-two-mirrors, which other lessons link to;
            // any other ⚓ line is a "Rests on" list.
            const rp = /^\s*⚓\s*(?:Reference Point|Ослонац)\s+\{([a-z0-9-]+)\}/.exec(lead);
            if (rp) {
                bq.classList.add('refpoint');
                bq.id = `rp-${rp[1]}`;
                const head = first.querySelector('strong') || first;
                const node = Array.from(head.childNodes).find((n) => n.nodeType === 3 && n.nodeValue.includes(`{${rp[1]}}`));
                if (node && RP[rp[1]]) node.nodeValue = node.nodeValue.replace(`{${rp[1]}}`, RP[rp[1]].no);
            } else if (/^\s*⚓/.test(lead)) {
                bq.classList.add('rests-on');
            }
        });

        root.querySelectorAll('a[href]').forEach((a) => {
            const href = a.getAttribute('href');
            if (/^https?:\/\//.test(href)) { a.target = '_blank'; a.rel = 'noopener noreferrer'; return; }
            numberCitation(a, href);
        });
    }

    /**
     * Offers a line break in a Lean name: after its namespace and, if the rest is long, after the underscore nearest
     * to the middle (in a name without one, before the capital letter nearest to it). Only a "tight" table uses it
     * (site.css).
     */
    function allowNameBreaks(code) {
        const name = code.textContent;
        if (code.children.length || /\s/.test(name)) return;
        const dot = name.lastIndexOf('.') + 1;
        const cuts = dot >= 4 && name.length - dot >= 5 ? [dot] : [];
        const from = cuts.length ? dot : 0;
        if (name.length - from > 21) {
            const off = (i) => Math.abs(i - (from + name.length) / 2);
            const places = (c, shift) => Array.from(name).map((x, i) => (c.test(x) ? i + shift : 0)).filter((i) => i > from + 3);
            const after = places(/_/, 1);
            const cut = after.length ? after : places(/[A-Z]/, 0);
            if (cut.length) cuts.push(cut.reduce((x, y) => (off(y) < off(x) ? y : x)));
        }
        if (!cuts.length) return;
        const ends = [...cuts, name.length];
        code.replaceChildren(...[0, ...cuts].flatMap((i, k) => (k ? [document.createElement('wbr')] : []).concat(name.slice(i, ends[k]))));
    }

    /**
     * A table that cannot shrink to the narrowest text column (648 px, on a screen 1280 px wide) becomes "tight":
     * less room between the columns, and Lean names that break where allowNameBreaks lets them.
     */
    const NARROWEST_COLUMN = 648;
    function fitTables(article) {
        const tables = Array.from(article.querySelectorAll('.table-wrap > table'));
        tables.forEach((tb) => { tb.classList.remove('tight'); tb.style.width = '0'; });
        const wide = tables.map((tb) => tb.offsetWidth > NARROWEST_COLUMN);
        tables.forEach((tb, i) => { tb.style.width = ''; tb.classList.toggle('tight', wide[i]); });
    }

    /**
     * Citations carry no number in the source; the number is computed from the registry and written here.
     *   [lesson](file.html) → "lesson 4.2" (also Lesson, and the Serbian cases лекција, лекције, лекцији, лекцију,
     *                         лекцијом, with or without a capital); a fragment may follow the file
     *   [§](file.html)      → "4.2"
     *   [RP](file.html#rp-key) → "RP 1.2"; [RP · Name](…) → "RP 1.2 · Name" (also "Reference Point", and the
     *                         Serbian ослонац, ослонца, ослонцу, ослонцем); [§](file.html#rp-key) → "1.2"
     * A link to anything that is not a registered lesson, or with any other text, is left as it is.
     */
    const CITE_LESSON = /^(?:[Ll]esson|[Лл]екциј(?:а|е|и|у|ом))$/;
    const CITE_RP = /^(RP|Reference Point|[Оо]слон(?:ац|ца|цу|цем))(?= · |$)/;
    function numberCitation(a, href) {
        const m = /^([a-z0-9_]+\.html)(?:#([a-z0-9-]+))?$/.exec(href);
        if (!m || !LESSON_NO[m[1]]) return;
        const node = a.firstChild;
        if (!node || node.nodeType !== 3) return;
        const text = node.nodeValue;
        const key = m[2] && /^rp-/.test(m[2]) ? m[2].slice(3) : null;
        if (key) {
            if (!RP[key] || RP[key].file !== m[1]) return;
            if (text === '§' && a.childNodes.length === 1) node.nodeValue = RP[key].no;
            else if (CITE_RP.test(text)) node.nodeValue = text.replace(CITE_RP, (word) => `${word}\u00a0${RP[key].no}`);
            else return;
        } else {
            if (a.childNodes.length !== 1) return;
            const no = LESSON_NO[m[1]][lang];
            if (text === '§') node.nodeValue = no;
            else if (CITE_LESSON.test(text)) node.nodeValue = `${text}\u00a0${no}`;
            else return;
        }
        a.classList.add('cite');
    }

    /* ------------------------------------------------------------------ Shell */

    const shell = {};

    function buildShell() {
        document.querySelectorAll('noscript').forEach((n) => n.remove());

        shell.skip = el('a', { class: 'skip-link', href: '#main' });

        shell.topbar = el('header', { class: 'topbar' });
        shell.menuBtn = el('button', { class: 'icon-btn menu-btn', type: 'button', 'aria-controls': 'sidebar', 'aria-expanded': 'false' });
        shell.menuBtn.innerHTML = ICON.menu;
        shell.brand = el('a', { class: 'brand' });
        shell.langSwitch = el('div', { class: 'lang-switch', role: 'group' });
        shell.langSwitch.innerHTML =
            '<button type="button" data-lang="en" title="English" lang="en"><span class="full">English</span><span class="short">EN</span></button>' +
            '<button type="button" data-lang="sr" title="Српски (ћирилица)" lang="sr-Cyrl"><span class="full">Српски</span><span class="short">Срп</span></button>';
        shell.progress = el('div', { class: 'progress', 'aria-hidden': 'true' });
        shell.topbar.append(shell.menuBtn, shell.brand, el('div', { class: 'topbar-spacer' }), shell.langSwitch, shell.progress);

        shell.root = el('div', { class: 'shell' });
        shell.sidebar = el('aside', { class: 'sidebar', id: 'sidebar' });
        shell.scrim = el('div', { class: 'scrim', 'aria-hidden': 'true' });
        shell.main = el('main', { class: 'main', id: 'main', tabindex: '-1' });
        shell.page = el('div', { class: 'page' });
        shell.main.appendChild(shell.page);
        shell.toc = el('aside', { class: 'toc' });
        shell.root.append(shell.sidebar, shell.scrim, shell.main, shell.toc);

        shell.toTop = el('button', { class: 'to-top', type: 'button' });
        shell.toTop.innerHTML = ICON.up;
        shell.toast = el('div', { class: 'toast', role: 'status', 'aria-live': 'polite' });

        body.prepend(shell.skip, shell.topbar, shell.root, shell.toTop, shell.toast);

        // Events
        shell.menuBtn.addEventListener('click', () => setNav(!body.classList.contains('nav-open')));
        shell.scrim.addEventListener('click', () => setNav(false));
        shell.langSwitch.addEventListener('click', (e) => {
            const b = e.target.closest('button[data-lang]');
            if (b && b.dataset.lang !== lang) setLanguage(b.dataset.lang);
        });
        shell.toTop.addEventListener('click', () => window.scrollTo({ top: 0 }));
        document.addEventListener('keydown', (e) => {
            if (e.key === 'Escape' && body.classList.contains('nav-open')) { setNav(false); shell.menuBtn.focus(); }
            const typing = /^(INPUT|TEXTAREA|SELECT)$/.test(document.activeElement && document.activeElement.tagName);
            if (e.key === '/' && !typing && !e.metaKey && !e.ctrlKey && !e.altKey) {
                e.preventDefault();
                if (window.matchMedia('(max-width: 1023px)').matches) setNav(true);
                const input = shell.sidebar.querySelector('input');
                if (input) input.focus();
            }
        });
        window.addEventListener('scroll', onScroll, { passive: true });
        window.addEventListener('resize', onScroll, { passive: true });
    }

    function el(tag, attrs) {
        const node = document.createElement(tag);
        if (attrs) Object.keys(attrs).forEach((k) => node.setAttribute(k, attrs[k]));
        return node;
    }

    function setNav(open) {
        body.classList.toggle('nav-open', open);
        shell.menuBtn.setAttribute('aria-expanded', String(open));
    }

    /* ------------------------------------------------------------------ Render */

    function renderChrome() {
        const s = t();
        document.documentElement.lang = s.htmlLang;
        document.documentElement.style.setProperty('--hue', lesson.hue);
        document.title = isHome ? `${s.site} — ${label(lesson)}` : `${label(lesson)} — ${s.site}`;

        shell.skip.textContent = s.skip;
        shell.menuBtn.setAttribute('aria-label', s.menu);
        shell.brand.href = hrefFor(ORDER[0]);
        shell.brand.innerHTML = `${BRAND_MARK}<span class="brand-name">${escapeHtml(s.site)}</span>`;
        shell.langSwitch.setAttribute('aria-label', s.langGroup);
        shell.langSwitch.querySelectorAll('button').forEach((b) => b.setAttribute('aria-pressed', String(b.dataset.lang === lang)));
        shell.toTop.setAttribute('aria-label', s.toTop);
        shell.toTop.title = s.toTop;

        renderSidebar();
    }

    function renderSidebar() {
        const s = t();
        const prevQuery = shell.sidebar.querySelector('input') ? shell.sidebar.querySelector('input').value : '';
        const scrollTop = shell.sidebar.scrollTop;

        const link = (c, extra) => {
            const current = c.file === lesson.file ? ' aria-current="page"' : '';
            const ch = CHAPTERS.find((x) => x.id === c.chapter);
            const no = lessonNo(c, lang);
            const haystack = `${no} ${c.en} ${c.sr} ${c.keys.en} ${c.keys.sr} ${ch ? `${ch.en} ${ch.sr}` : ''}`.toLowerCase();
            return `<li data-search="${escapeHtml(haystack)}"><a class="side-link${extra || ''}" href="${hrefFor(c)}"${current} style="--hue:${c.hue}">` +
                `<span class="side-emoji" aria-hidden="true">${c.emoji}</span><span class="side-label">${escapeHtml(label(c))}</span>` +
                (no ? `<span class="side-no" title="${escapeHtml(s.lessonNo(no))}">${escapeHtml(no)}</span>` : '') + `</a></li>`;
        };

        let html = `<div class="side-search">${ICON.search}<input type="search" placeholder="${escapeHtml(s.filter)}" aria-label="${escapeHtml(s.filter)}" autocomplete="off" spellcheck="false"><kbd aria-hidden="true">/</kbd></div>`;
        html += `<nav aria-label="${escapeHtml(s.contents)}"><ul class="side-list">${link(ORDER[0], ' side-home')}</ul>`;
        TIERS.forEach((tier) => {
            const tr = tier[lang];
            html += `<div class="side-tier"><div class="side-tier-head"><b>${escapeHtml(tr.label)}</b><span>${escapeHtml(tr.title)}</span></div>`;
            CHAPTERS.filter((ch) => ch.tier === tier.id).forEach((ch) => {
                const head = chapterNo(ch)
                    ? `<div class="side-part"><b>${escapeHtml(s.chapterLabel(chapterNo(ch)))}</b><span>${escapeHtml(label(ch))}</span></div>`
                    : '';
                html += `<div class="side-group">${head}<ul class="side-list">${lessonsOf(ch).map((c) => link(c)).join('')}</ul></div>`;
            });
            html += '</div>';
        });
        html += `<p class="side-empty" hidden>${escapeHtml(s.noMatch)}</p></nav>`;
        shell.sidebar.innerHTML = html;

        const input = shell.sidebar.querySelector('input');
        input.value = prevQuery;
        input.addEventListener('input', () => filterSidebar(input.value));
        input.addEventListener('keydown', (e) => {
            if (e.key === 'Enter') {
                const first = shell.sidebar.querySelector('li:not([hidden]) a');
                if (first) location.href = first.href;
            } else if (e.key === 'Escape' && input.value) {
                e.stopPropagation();
                input.value = '';
                filterSidebar('');
            }
        });
        if (prevQuery) filterSidebar(prevQuery);
        shell.sidebar.scrollTop = scrollTop;
    }

    /** On first load, make sure the current chapter is visible in the sidebar list. */
    function revealCurrentInSidebar() {
        const current = shell.sidebar.querySelector('[aria-current="page"]');
        if (!current) return;
        const box = shell.sidebar.getBoundingClientRect();
        const r = current.getBoundingClientRect();
        if (r.top < box.top + 60 || r.bottom > box.bottom - 20) {
            shell.sidebar.scrollTop += r.top - box.top - box.height / 2 + r.height / 2;
        }
    }

    function filterSidebar(q) {
        const query = q.trim().toLowerCase();
        let shown = 0;
        shell.sidebar.querySelectorAll('li[data-search]').forEach((li) => {
            const hit = !query || li.dataset.search.includes(query);
            li.hidden = !hit;
            if (hit) shown++;
        });
        shell.sidebar.querySelectorAll('.side-group, .side-tier').forEach((g) => {
            g.hidden = !g.querySelector('li:not([hidden])');
        });
        shell.sidebar.querySelector('.side-empty').hidden = shown > 0;
    }

    function renderPage() {
        const s = t();
        const hasTranslation = !!sources[lang];
        const md = sources[lang] || sources.en || '';
        const contentLang = hasTranslation ? lang : 'en';

        const article = el('article', { class: 'prose', lang: I18N[contentLang].htmlLang });
        article.innerHTML = markdownToHtml(md);

        const frag = document.createDocumentFragment();

        if (isHome) {
            frag.appendChild(homeHero());
            frag.appendChild(chapterGrid());
            const sep = el('hr', { class: 'home-doc-sep' });
            frag.appendChild(sep);
            const firstH1 = article.querySelector('h1');
            if (firstH1) firstH1.id = 'plan';
        } else {
            const hero = el('header', { class: 'doc-hero' });
            const ch = lessonChapter;
            const tier = TIERS.find((x) => x.id === ch.tier)[lang];
            const eyebrowLabel = chapterNo(ch) ? s.chapterLabel(chapterNo(ch)) : tier.label;
            const eyebrowTitle = chapterNo(ch) ? label(ch) : tier.title;
            hero.innerHTML = `<a class="eyebrow" href="${hrefFor(ORDER[0])}#ch-${ch.id}"><span class="dot"></span>${escapeHtml(eyebrowLabel)}` +
                `<span class="eyebrow-title">· ${escapeHtml(eyebrowTitle)}</span></a>`;
            const first = article.firstElementChild;
            if (first && first.tagName === 'H1') {
                hero.appendChild(first);
                const next = article.firstElementChild;
                if (next && next.tagName === 'HR') next.remove();
            }
            const meta = el('div', { class: 'doc-meta' });
            const sections = article.querySelectorAll('h2').length;
            meta.innerHTML = `<span>${ICON.clock}${escapeHtml(s.readTime(readingMinutes(md)))}</span>` +
                (sections ? `<span>${ICON.list}${escapeHtml(s.sections(sections))}</span>` : '') +
                `<span>${ICON.page}${escapeHtml(s.lessonNo(lessonNo(lesson, lang)))}</span>`;
            hero.appendChild(meta);
            frag.appendChild(hero);
        }

        if (!hasTranslation && lang !== 'en') {
            const notice = el('div', { class: 'notice', role: 'note' });
            notice.innerHTML = `${ICON.info}<span>${escapeHtml(s.missing)}</span>`;
            frag.appendChild(notice);
        }

        enhance(article);
        frag.appendChild(article);
        frag.appendChild(pager());

        const footer = el('footer', { class: 'site-footer' });
        footer.innerHTML = `<span>${escapeHtml(s.footer)}</span>`;
        frag.appendChild(footer);

        shell.page.replaceChildren(frag);
        fitTables(article);
        if (document.fonts && document.fonts.ready) document.fonts.ready.then(() => { if (article.isConnected) fitTables(article); });
        renderToc(article);
    }

    function readingMinutes(md) {
        const words = splitMath(md).text
            .replace(/<svg[\s\S]*?<\/svg>/g, ' ')
            .replace(/```[\s\S]*?```/g, ' ')
            .split(/\s+/).filter((w) => /[\p{L}\p{N}]/u.test(w)).length;
        return Math.max(1, Math.round(words / 190));
    }

    function homeHero() {
        const s = t();
        const firstLesson = ORDER[1];
        const hero = el('section', { class: 'home-hero' });
        hero.innerHTML =
            `<div><span class="eyebrow"><span class="dot"></span>${escapeHtml(label(lesson))}</span>` +
            `<h1>${escapeHtml(s.site)}</h1>` +
            `<p class="lead">${escapeHtml(s.tagline)}</p>` +
            `<div class="actions">` +
            `<a class="btn btn-primary" href="${hrefFor(firstLesson)}">${escapeHtml(s.startReading)} ${ICON.right}</a>` +
            `<a class="btn btn-ghost" href="#plan">${escapeHtml(s.masterPlan)} ${ICON.down}</a></div>` +
            `<div class="stats"><span>${s.statLessons(ORDER.length - 1)}</span><span>${s.statChapters(CHAPTERS.filter(chapterNo).length)}</span><span>${s.statLangs}</span></div></div>` +
            heroArt();
        return hero;
    }

    function chapterGrid() {
        const s = t();
        const wrap = el('section', { class: 'chapters', 'aria-label': s.contents });
        const row = (c) =>
            `<li><a class="plan-row" href="${hrefFor(c)}" style="--hue:${c.hue}">` +
            `<span class="plan-emoji" aria-hidden="true">${c.emoji}</span>` +
            `<span class="plan-title">${escapeHtml(label(c))}</span>` +
            `<span class="plan-no" title="${escapeHtml(s.lessonNo(lessonNo(c, lang)))}">${escapeHtml(lessonNo(c, lang))}</span></a></li>`;
        let html = '';
        TIERS.forEach((tier) => {
            const tr = tier[lang];
            const chapters = CHAPTERS.filter((ch) => ch.tier === tier.id);
            // A tier with one chapter that has no number (the bridge, the appendices) shows no chapter heading.
            const single = chapters.length === 1 && !chapterNo(chapters[0]);
            html += `<div class="tier-head"${single ? ` id="ch-${chapters[0].id}"` : ''}><span class="tier-label">${escapeHtml(tr.label)}</span>` +
                `<h2>${escapeHtml(tr.title)}</h2></div><div class="plan-cols">`;
            chapters.forEach((ch) => {
                const items = lessonsOf(ch);
                html += `<section class="plan-ch"${single ? '' : ` id="ch-${ch.id}"`}>`;
                if (!single) {
                    html += `<div class="plan-ch-head"><span class="roman">${escapeHtml(s.chapterLabel(chapterNo(ch)))}</span>` +
                        `<h3>${escapeHtml(label(ch))}</h3></div>`;
                }
                html += `<ol class="plan-list">${items.map(row).join('')}</ol></section>`;
            });
            html += `</div>`;
        });
        wrap.innerHTML = html;
        return wrap;
    }

    function pager() {
        const s = t();
        const nav = el('nav', { class: 'pager', 'aria-label': `${s.prev} / ${s.next}` });
        const prev = ORDER[lessonIndex - 1];
        const next = ORDER[lessonIndex + 1];
        let html = '';
        if (prev) html += `<a class="prev" href="${hrefFor(prev)}" rel="prev"><span class="dir">${ICON.left}${escapeHtml(s.prev)}</span><span class="ttl">${prev.emoji} ${escapeHtml(label(prev))}</span></a>`;
        if (next) html += `<a class="next" href="${hrefFor(next)}" rel="next"><span class="dir">${escapeHtml(s.next)}${ICON.right}</span><span class="ttl">${next.emoji} ${escapeHtml(label(next))}</span></a>`;
        nav.innerHTML = html;
        return nav;
    }

    let tocLinks = [];
    let headings = [];

    function renderToc(article) {
        headings = Array.from(article.querySelectorAll('h2'));
        tocLinks = [];
        if (headings.length < 2) { shell.toc.innerHTML = ''; return; }
        const ol = el('ol');
        headings.forEach((h) => {
            const clone = h.cloneNode(true);
            clone.querySelectorAll('.anchor, .katex-mathml').forEach((n) => n.remove());
            const li = el('li');
            const a = el('a', { href: `#${h.id}` });
            a.innerHTML = clone.innerHTML;
            li.appendChild(a);
            ol.appendChild(li);
            tocLinks.push(a);
        });
        shell.toc.replaceChildren();
        const title = el('div', { class: 'toc-title' });
        title.textContent = t().onThisPage;
        shell.toc.append(title, ol);
        onScroll();
    }

    /* ------------------------------------------------------------------ Scroll */

    let ticking = false;
    function onScroll() {
        if (ticking) return;
        ticking = true;
        requestAnimationFrame(() => {
            ticking = false;
            const doc = document.documentElement;
            const max = doc.scrollHeight - window.innerHeight;
            const p = max > 0 ? Math.min(1, window.scrollY / max) : 0;
            shell.progress.style.transform = `scaleX(${p})`;
            shell.toTop.classList.toggle('show', window.scrollY > window.innerHeight * 1.2);

            const active = currentSectionIndex();
            tocLinks.forEach((a, i) => a.classList.toggle('active', i === active));
        });
    }

    function currentSectionIndex() {
        const offset = 110;
        let idx = -1;
        for (let i = 0; i < headings.length; i++) {
            if (headings[i].getBoundingClientRect().top - offset <= 0) idx = i;
            else break;
        }
        if (window.innerHeight + window.scrollY >= document.documentElement.scrollHeight - 4 && headings.length) {
            idx = headings.length - 1;
        }
        return idx;
    }

    /* ------------------------------------------------------------------ Actions */

    function setLanguage(next) {
        // Keep the reader at the same section: ids are language-independent.
        const idx = currentSectionIndex();
        const anchorId = idx >= 0 && headings[idx] ? headings[idx].id : null;
        const delta = anchorId ? headings[idx].getBoundingClientRect().top : 0;

        lang = next;
        try { localStorage.setItem(STORAGE_KEY, lang); } catch (e) { /* ignore */ }
        const url = new URL(location.href);
        url.searchParams.set('lang', lang);
        history.replaceState(null, '', url);

        renderChrome();
        renderPage();

        const target = anchorId && document.getElementById(anchorId);
        if (target) {
            const top = target.getBoundingClientRect().top + window.scrollY - delta;
            window.scrollTo({ top, behavior: 'instant' });
        }
        onScroll();
    }

    function copySectionLink(id) {
        const url = new URL(location.href);
        url.searchParams.set('lang', lang);
        url.hash = id;
        history.replaceState(null, '', url);
        const done = () => toast(t().copied);
        if (navigator.clipboard && window.isSecureContext) {
            navigator.clipboard.writeText(url.href).then(done, done);
        } else {
            done();
        }
    }

    let toastTimer = null;
    function toast(msg) {
        shell.toast.textContent = msg;
        shell.toast.classList.add('show');
        clearTimeout(toastTimer);
        toastTimer = setTimeout(() => shell.toast.classList.remove('show'), 1800);
    }

    /* ------------------------------------------------------------------ Boot */

    buildShell();
    renderChrome();
    renderPage();
    revealCurrentInSidebar();

    // Close the mobile drawer when navigating within the page.
    shell.page.addEventListener('click', (e) => {
        if (e.target.closest('a[href^="#"]')) setNav(false);
    });

    // The browser's own #hash jump happens before content exists; redo it once
    // rendered, and again once web fonts settle the layout.
    if (location.hash) {
        const jump = () => {
            const target = document.getElementById(decodeURIComponent(location.hash.slice(1)));
            if (!target) return;
            target.scrollIntoView({ behavior: 'instant', block: 'start' });
            // The id did not exist when the browser resolved the hash, so :target does not match: mark it by hand.
            document.querySelectorAll('.is-target').forEach((n) => n.classList.remove('is-target'));
            target.classList.add('is-target');
        };
        requestAnimationFrame(jump);
        if (document.fonts && document.fonts.ready) document.fonts.ready.then(jump);
    }
})();

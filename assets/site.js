/**
 * Geometry, Flow & Topology Suite — shared page runtime.
 *
 * Single source of truth for: chapter registry & reading order, bilingual UI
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

    const PARTS = {
        I: {
            en: { label: 'Part I', title: 'Geometry, Topology & Physics' },
            sr: { label: 'Део I', title: 'Геометрија, топологија и физика' }
        },
        II: {
            en: { label: 'Part II', title: 'AI & Deep Learning Discoveries' },
            sr: { label: 'Део II', title: 'Вештачка интелигенција и открића дубоког учења' }
        },
        III: {
            en: { label: 'Part III', title: 'Quantum Mechanics: A Mathematical Guide' },
            sr: { label: 'Део III', title: 'Квантна механика: математички водич' }
        },
        IV: {
            en: { label: 'Part IV', title: 'Differential Geometry: Curves & Surfaces' },
            sr: { label: 'Део IV', title: 'Диференцијална геометрија: криве и површи' }
        },
        V: {
            en: { label: 'Part V', title: 'Bridges: Connections & Applications' },
            sr: { label: 'Део V', title: 'Мостови: везе и примене' }
        },
        VI: {
            en: { label: 'Part VI', title: 'Euclidean & Hyperbolic Geometry' },
            sr: { label: 'Део VI', title: 'Еуклидска и хиперболичка геометрија' }
        }
    };

    // Reading order (prev/next follows this list).
    const CHAPTERS = [
        { file: 'index.html', part: null, emoji: '📖', hue: 265,
          en: 'Master Textbook Plan', sr: 'Главни план уџбеника',
          keys: { en: 'Book architecture · 6 parts', sr: 'Архитектура књиге · 6 делова' } },
        { file: '02_poincare_curves.html', part: 'I', emoji: '🌐', hue: 235,
          en: 'Poincaré Models & Drawings', sr: 'Поенкареови модели и цртежи',
          keys: { en: 'Hyperbolic disk · geodesics · Escher', sr: 'Хиперболички диск · геодезијске линије · Ешер' } },
        { file: '03_pursuit_geometry.html', part: 'I', emoji: '🐺', hue: 30,
          en: 'Pursuit & Jacobi Fields', sr: 'Потера и Јакобијева поља',
          keys: { en: 'Pursuit curves · tractrix · Jacobi fields', sr: 'Криве потере · трактриса · Јакобијева поља' } },
        { file: '05_fractals.html', part: 'I', emoji: '🌀', hue: 150,
          en: 'Fractals', sr: 'Фрактали',
          keys: { en: 'Self-similarity · Hausdorff dimension', sr: 'Самосличност · Хаусдорфова димензија' } },
        { file: '06_gauss_bonnet.html', part: 'I', emoji: '🌶️', hue: 18,
          en: 'Gauss-Bonnet', sr: 'Гаус–Боне',
          keys: { en: 'Curvature · Euler characteristic · area defect', sr: 'Кривина · Ојлерова карактеристика · дефект површине' } },
        { file: '07_thurston_geometries.html', part: 'I', emoji: '📐', hue: 290,
          en: 'Thurston 8', sr: 'Терстонових 8',
          keys: { en: 'Eight model geometries · classification', sr: 'Осам модел-геометрија · класификација' } },
        { file: '08_perelman_poincare.html', part: 'I', emoji: '🌌', hue: 255,
          en: 'Perelman & Poincaré', sr: 'Перелман и Поенкаре',
          keys: { en: 'Ricci flow · Poincaré conjecture', sr: 'Ричијев ток · Поенкареова хипотеза' } },
        { file: '09_map_coloring.html', part: 'I', emoji: '🎨', hue: 340,
          en: 'Map Coloring & 4-Color', sr: 'Бојење мапа и 4 боје',
          keys: { en: 'Four Color Theorem · Heawood · surfaces', sr: 'Теорема о четири боје · Хивуд · површи' } },
        { file: '10_topological_gluing.html', part: 'I', emoji: '🧵', hue: 55,
          en: 'Topological Gluing & Surgery', sr: 'Тополошко лепљење и хирургија',
          keys: { en: 'Connected sums · surgery · obstructions', sr: 'Повезане суме · хирургија · опструкције' } },
        { file: '11_schwarzschild_kerr_relativity.html', part: 'I', emoji: '🌌', hue: 275,
          en: 'Schwarzschild & Kerr GR', sr: 'Шварцшилд и Кер (ОТР)',
          keys: { en: 'Black holes · Riemann curvature · WWI history', sr: 'Црне рупе · Риманова кривина · историја из Првог светског рата' } },
        { file: '12_pulsars_kerr_observables.html', part: 'I', emoji: '⚡', hue: 205,
          en: 'Pulsars & Kerr Observables', sr: 'Пулсари и Керове опсервабле',
          keys: { en: 'ISCO · Lense–Thirring · pulsar timing', sr: 'ISCO · Ленсе–Тиринг · тајминг пулсара' } },
        { file: '13_spin_orbit_coupling.html', part: 'I', emoji: '⚛️', hue: 185,
          en: 'Spin-Orbit Coupling', sr: 'Спин-орбитна спрега',
          keys: { en: 'L·S · Thomas precession · fine structure', sr: 'L·S · Томасова прецесија · фина структура' } },
        { file: '14_string_theory_dimensions.html', part: 'I', emoji: '🎻', hue: 305,
          en: 'String Theory & Dimensions', sr: 'Теорија струна и димензије',
          keys: { en: '26D & 10D · Calabi–Yau · M-theory', sr: '26D и 10D · Калаби–Јау · М-теорија' } },
        { file: '15_fields_medal_laureates.html', part: 'I', emoji: '🏅', hue: 75,
          en: 'Fields Medal Laureates', sr: 'Добитници Филдсове медаље',
          keys: { en: 'History · laureates · breakthroughs', sr: 'Историја · добитници · открића' } },
        { file: '17_lagrangian_mechanics_inertia.html', part: 'I', emoji: '⚙️', hue: 65,
          en: 'Lagrangian Mechanics & Inertia', sr: 'Лагранжева механика и инерција',
          keys: { en: 'Euler–Lagrange · inertia tensor · heavy top', sr: 'Ојлер–Лагранж · тензор инерције · тешка чигра' } },
        { file: '18_hamiltonian_quantum_transition.html', part: 'I', emoji: '🌌', hue: 295,
          en: 'Hamiltonian & Quantum Transition', sr: 'Хамилтонијан и прелаз у квантно',
          keys: { en: 'Phase space · Poisson brackets · quantization', sr: 'Фазни простор · Пуасонове заграде · квантизација' } },
        { file: '19_many_particle_born_oppenheimer.html', part: 'I', emoji: '🧬', hue: 160,
          en: 'Many-Particle & Born-Oppenheimer', sr: 'Више честица и Борн–Опенхајмер',
          keys: { en: 'Schrödinger operators · PES · Slater determinants', sr: 'Шредингерови оператори · PES · Слејтерове детерминанте' } },
        { file: '04_ai_calculus_adam.html', part: 'II', emoji: '⚡', hue: 350,
          en: 'Calculus & ADAM Optimizer', sr: 'Диференцијални рачун и ADAM',
          keys: { en: 'Gradients · Hessian · momentum', sr: 'Градијенти · хесијан · момент' } },
        { file: '16_ai_deep_learning_geometry.html', part: 'II', emoji: '🤖', hue: 15,
          en: 'CNNs & Latent Geometry', sr: 'CNN мреже и латентна геометрија',
          keys: { en: 'Convolutions · backprop · attention', sr: 'Конволуције · пропагација уназад · пажња' } },
        // Part III — a guided reading of Gustafson & Sigal, "Mathematical Concepts of Quantum Mechanics"
        { file: '20_qm_map.html', part: 'III', emoji: '🗺️', hue: 200,
          en: 'Map of the Book', sr: 'Мапа књиге',
          keys: { en: 'Gustafson & Sigal · 27 chapters at a glance', sr: 'Густафсон и Сигал · 27 поглавља укратко' } },
        { file: '21_qm_foundations.html', part: 'III', emoji: '⚛️', hue: 220,
          en: 'Foundations: States & Dynamics', sr: 'Основе: стања и динамика',
          keys: { en: 'Hilbert space · self-adjointness · quantization', sr: 'Хилбертов простор · самоадјунгованост · квантизација' } },
        { file: '22_qm_spectrum_scattering.html', part: 'III', emoji: '🎼', hue: 250,
          en: 'Spectrum, Bound States & Scattering', sr: 'Спектар, везана стања и расејање',
          keys: { en: 'Resolvent · min-max · wave operators', sr: 'Резолвента · минимакс · таласни оператори' } },
        { file: '23_qm_atoms_perturbation.html', part: 'III', emoji: '🔬', hue: 280,
          en: 'Atoms, Molecules & Feshbach–Schur', sr: 'Атоми, молекули и Фешбах–Шур',
          keys: { en: 'Essential spectrum · Schur complement · Zeeman effect', sr: 'Есенцијални спектар · Шуров комплемент · Земанов ефекат' } },
        { file: '24_qm_born_oppenheimer_berry.html', part: 'III', emoji: '🧭', hue: 160,
          en: 'Born–Oppenheimer & Berry Phase', sr: 'Борн–Опенхајмер и Беријева фаза',
          keys: { en: 'Adiabatic theorem · gauge fields · Chern numbers', sr: 'Адијабатска теорема · калибрациона поља · Чернови бројеви' } },
        { file: '25_qm_many_body_hvz.html', part: 'III', emoji: '🧩', hue: 130,
          en: 'Many-Body Systems & HVZ', sr: 'Системи више честица и HVZ',
          keys: { en: 'Clusters · thresholds · asymptotic completeness', sr: 'Кластери · прагови · асимптотска потпуност' } },
        { file: '26_qm_mean_field_fock.html', part: 'III', emoji: '🫧', hue: 190,
          en: 'Mean Fields & Fock Space', sr: 'Средња поља и Фоков простор',
          keys: { en: 'Hartree–Fock · Gross–Pitaevskii · second quantization', sr: 'Хартри–Фок · Грос–Питаевски · друга квантизација' } },
        { file: '27_qm_paths_semiclassics.html', part: 'III', emoji: '🛤️', hue: 40,
          en: 'Path Integrals & Semiclassics', sr: 'Интеграли по путањама и семикласика',
          keys: { en: 'Trotter formula · stationary phase · resonances', sr: 'Тротерова формула · стационарна фаза · резонанције' } },
        { file: '28_qm_statistics_open_systems.html', part: 'III', emoji: '🌡️', hue: 10,
          en: 'Quantum Statistics & Open Systems', sr: 'Квантна статистика и отворени системи',
          keys: { en: 'Density matrices · Gibbs states · Lindblad', sr: 'Матрице густине · Гибсова стања · Линдблад' } },
        { file: '29_qm_photons_qed_rg.html', part: 'III', emoji: '💡', hue: 55,
          en: 'Photons, QED & Renormalization', sr: 'Фотони, QED и ренормализација',
          keys: { en: 'Field quantization · Pauli–Fierz · renormalization group', sr: 'Квантизација поља · Паули–Фирц · ренормализациона група' } },
        { file: '30_qm_math_toolbox.html', part: 'III', emoji: '🧮', hue: 300,
          en: 'The Mathematical Toolbox', sr: 'Математички алат',
          keys: { en: 'Operator theory · calculus of variations', sr: 'Теорија оператора · варијациони рачун' } },
        // Part IV — a guided reading of Pinkall & Gross, "Differential Geometry: From Elastic Curves to Willmore Surfaces"
        { file: '31_dg_map.html', part: 'IV', emoji: '🗺️', hue: 170,
          en: 'Map of Part IV', sr: 'Мапа дела IV',
          keys: { en: 'Pinkall & Gross · curves ↔ surfaces', sr: 'Пинкал и Грос · криве ↔ површи' } },
        { file: '32_dg_curves_elastica.html', part: 'IV', emoji: '🪢', hue: 25,
          en: 'Curves & Euler\'s Elastica', sr: 'Криве и Ојлерова еластика',
          keys: { en: 'Arclength · bending energy · pendulum equation', sr: 'Дужина лука · енергија савијања · једначина клатна' } },
        { file: '33_dg_plane_curves.html', part: 'IV', emoji: '🌀', hue: 210,
          en: 'Plane Curves & Winding Numbers', sr: 'Равне криве и број намотаја',
          keys: { en: 'Signed curvature · Whitney–Graustein', sr: 'Означена кривина · Витни–Граустајн' } },
        { file: '34_dg_space_curves.html', part: 'IV', emoji: '🧬', hue: 140,
          en: 'Space Curves & Vortex Filaments', sr: 'Просторне криве и вртложне нити',
          keys: { en: 'Parallel frames · torsion · filament flow', sr: 'Паралелни репери · торзија · ток вртложне нити' } },
        { file: '35_dg_surfaces_curvature.html', part: 'IV', emoji: '🌐', hue: 245,
          en: 'Surfaces & Curvature', sr: 'Површи и кривина',
          keys: { en: 'Metric · shape operator · Theorema Egregium', sr: 'Метрика · оператор облика · Theorema Egregium' } },
        { file: '36_dg_gauss_bonnet_closed.html', part: 'IV', emoji: '🍩', hue: 330,
          en: 'Gauss–Bonnet & Closed Surfaces', sr: 'Гаус–Боне и затворене површи',
          keys: { en: 'Holonomy · genus · Boy\'s theorem', sr: 'Холономија · род · Бојева теорема' } },
        { file: '37_dg_variations_willmore.html', part: 'IV', emoji: '🫧', hue: 285,
          en: 'Soap Films & Willmore Surfaces', sr: 'Опне од сапунице и Вилморове површи',
          keys: { en: 'Minimal surfaces · CMC · Willmore conjecture', sr: 'Минималне површи · CMC · Вилморова хипотеза' } },
        // Part V — bridges between the parts
        { file: '43_bridges_map.html', part: 'V', emoji: '🌉', hue: 210,
          en: 'Map of the Bridges', sr: 'Мапа мостова',
          keys: { en: 'How the parts connect · reading paths', sr: 'Како се делови повезују · путеви читања' } },
        { file: '38_dg_covariant_riemann.html', part: 'V', emoji: '🔄', hue: 195,
          en: 'Covariant Derivative & Riemann Tensor', sr: 'Коваријантни извод и Риманов тензор',
          keys: { en: 'Christoffel symbols · parallel transport · Coriolis', sr: 'Кристофелови симболи · паралелни пренос · Кориолис' } },
        { file: '50_rotating_frames_torsion_crystals.html', part: 'V', emoji: '🌀', hue: 175,
          en: 'Rotating Frames, Torsion & Crystals', sr: 'Ротирајуће координате, торзија и кристали',
          keys: { en: 'Born disk · off-diagonal Riemann · Burgers circuit · disclinations', sr: 'Борнов диск · недијагонални Риман · Бургерсов циклус · дисклинације' } },
        { file: '39_residues_contours.html', part: 'V', emoji: '⭕', hue: 320,
          en: 'Residues & Contour Integrals', sr: 'Резидууми и контурни интеграли',
          keys: { en: 'Winding numbers · hyperbolic plane · poles in QM', sr: 'Бројеви намотаја · хиперболичка раван · полови у КМ' } },
        { file: '40_riemann_zeta.html', part: 'V', emoji: '🎼', hue: 265,
          en: 'Riemann Zeta Function', sr: 'Риманова зета функција',
          keys: { en: 'Primes · explicit formula · Selberg · Riemann hypothesis', sr: 'Прости бројеви · експлицитна формула · Селберг · Риманова хипотеза' } },
        { file: '41_projective_geometry.html', part: 'V', emoji: '🔭', hue: 35,
          en: 'Projective Geometry', sr: 'Пројективна геометрија',
          keys: { en: 'Desargues · cross-ratio · Klein model · quantum rays', sr: 'Дезарг · дворазмера · Клајнов модел · квантни зраци' } },
        { file: '42_quaternions_octonions.html', part: 'V', emoji: '🧊', hue: 185,
          en: 'Quaternions & Octonions', sr: 'Кватерниони и октониони',
          keys: { en: 'Rotations · spin · Hurwitz · Hopf · E8', sr: 'Ротације · спин · Хурвиц · Хопф · E8' } },
        { file: '44_mapping_sphere_s2.html', part: 'V', emoji: '🌍', hue: 200,
          en: 'Mapping the Sphere & S2', sr: 'Мапирање сфере и S2',
          keys: { en: 'Mercator · Hilbert curve · Google S2 · H3', sr: 'Меркатор · Хилбертова крива · Google S2 · H3' } },
        { file: '45_energy_landscapes_morse.html', part: 'V', emoji: '⛰️', hue: 25,
          en: 'Energy Landscapes & Morse Theory', sr: 'Енергетски пејзажи и Морсова теорија',
          keys: { en: 'Saddles · catenoid jump · Landau–Zener', sr: 'Седла · скок катеноида · Ландау–Зинер' } },
        { file: '46_discrete_geometry.html', part: 'V', emoji: '🔺', hue: 140,
          en: 'Discrete Differential Geometry', sr: 'Дискретна диференцијална геометрија',
          keys: { en: 'Angle defect · cotan Laplacian · circle packings', sr: 'Угаони дефект · котангенсни лапласијан · паковања кругова' } },
        { file: '47_information_geometry.html', part: 'V', emoji: '🧠', hue: 300,
          en: 'Information Geometry & AI', sr: 'Информациона геометрија и машинско учење',
          keys: { en: 'Fisher metric · natural gradient · hyperbolic Gaussians', sr: 'Фишерова метрика · природни градијент · хиперболичке Гаусове расподеле' } },
        { file: '48_dna_ribbons_linking.html', part: 'V', emoji: '🎀', hue: 95,
          en: 'DNA, Ribbons & Linking', sr: 'ДНК, траке и уланчавање',
          keys: { en: 'Linking number · twist · writhe · supercoiling', sr: 'Број уланчавања · увијање · завојитост · суперувијање' } },
        { file: '49_lean_concept_map.html', part: 'V', emoji: '🔷', hue: 250,
          en: 'Lean: A Map of Concepts', sr: 'Lean: мапа појмова',
          keys: { en: 'Proof assistant · Mathlib · concept graph', sr: 'Доказивач теорема · Mathlib · граф појмова' } },
        { file: '57_reflections_spin_quantum_jumps.html', part: 'V', emoji: '🪞', hue: 285,
          en: 'Reflections, Spin & Quantum Jumps', sr: 'Рефлексије, спин и квантни скокови',
          keys: { en: 'Two mirrors · Pauli matrices · pencils of cycles · Grover · quantum trajectories', sr: 'Два огледала · Паулијеве матрице · праменови циклова · Гровер · квантне трајекторије' } },
        { file: '58_local_curvature_quantum_gravity.html', part: 'V', emoji: '🔬', hue: 60,
          en: 'The ε-Ball: Local Curvature, Quantum & Gravity', sr: 'ε-лопта: локална кривина, кванти и гравитација',
          keys: { en: 'Normal coordinates · Bertrand–Puiseux · comparison theorems · equivalence principle · heat kernel · Hawking & Unruh', sr: 'Нормалне координате · Бертран–Пизе · теореме поређења · принцип еквиваленције · топлотно језгро · Хокинг и Унру' } },
        { file: '59_mirrors_transport_lie_riemann.html', part: 'V', emoji: '🔁', hue: 155,
          en: 'Count the Mirrors: Transport & Curvature', sr: 'Пребројте огледала: пренос и кривина',
          keys: { en: 'One mirror · parity & momentum · transvections · holonomy · Foucault · magnetic translations · Lie dragging · Killing fields', sr: 'Једно огледало · парност и импулс · трансвекције · холономија · Фуко · магнетске транслације · Лијево превлачење · Килингова поља' } },
        { file: '60_torsion_defects_strong_sources.html', part: 'V', emoji: '🔩', hue: 5,
          en: 'Torsion: Defects, Spacetime & Strong Sources', sr: 'Торзија: дефекти, простор-време и јаки извори',
          keys: { en: 'Volterra defects · Burgers vector · disclination dipoles · teleparallel gravity · Einstein–Cartan · cosmic strings · Wilson loops · confinement', sr: 'Волтерини дефекти · Бургерсов вектор · диполи дисклинација · телепаралелна гравитација · Ајнштајн–Картан · космичке струне · Вилсонове петље · заточење' } },
        { file: '61_hyperbolic_reflections_born_oppenheimer.html', part: 'V', emoji: '🌠', hue: 230,
          en: 'Hyperbolic Mirrors: Boosts, Quanta & Born–Oppenheimer', sr: 'Хиперболичка огледала: бустови, кванти и Борн–Опенхајмер',
          keys: { en: 'Lorentz boosts · Lobachevsky\'s angle · aberration · Wigner–Thomas rotation · fine structure · Bogoliubov · squeezing · Unruh · Kato\'s transport · conical intersections', sr: 'Лоренцови бустови · угао Лобачевског · аберација · Вигнер–Томасова ротација · фина структура · Богољубов · стискање · Унру · Катов пренос · конусни пресеци' } },
        { file: '62_quantum_first_mirrors_fields_gravity.html', part: 'V', emoji: '💎', hue: 180,
          en: 'Quantum-First Geometry: Mirrors, Fields & Gravity', sr: 'Квантно заснована геометрија: огледала, поља и гравитација',
          keys: { en: 'commuting mirrors · codimension ladder · hinges · Regge calculus · ε-ball · normal coordinates · vacuum tides · Bisognano–Wichmann · Weyl group · Wilson loops · Planck length · Connes\'s distance', sr: 'огледала која комутирају · лествица кодимензија · шарке · Ређеов рачун · ε-лопта · нормалне координате · вакуумске плиме · Бизоњано–Вихман · Вејлова група · Вилсонове петље · Планкова дужина · Коново растојање' } },
        { file: '63_force_fields_curvature_relativity.html', part: 'V', emoji: '🪐', hue: 45,
          en: 'Force Fields as Curvature: Orbits, Focusing & Kaluza–Klein', sr: 'Поља сила као кривина: орбите, фокусирање и Калуца–Клајн',
          keys: { en: 'Jacobi–Maupertuis metric · Kepler\'s three signs · Levi-Civita squaring · fly-by deflection · Raychaudhuri focusing · Schwarzschild interior · optical metric · Gibbons–Werner · velocity space · rotating disk · Kaluza–Klein · Lorentz force', sr: 'Јакоби–Мопертуијева метрика · три Кеплерова знака · Леви-Чивитино квадрирање · скретање при пролету · Рајчаудуријево фокусирање · Шварцшилдово унутрашње решење · оптичка метрика · Гибонс–Вернер · простор брзина · ротирајући диск · Калуца–Клајн · Лоренцова сила' } },
        // Part VI — a guided reading of Zoran Lučić, "Euklidska i hiperbolička geometrija" + Riemannian synthesis
        { file: '51_ehg_map.html', part: 'VI', emoji: '🏛️', hue: 215,
          en: 'Map of Part VI', sr: 'Мапа дела VI',
          keys: { en: 'Zoran Lučić · 5 axiom groups · 35 sections', sr: 'Зоран Лучић · 5 група аксиома · 35 одељака' } },
        { file: '52_ehg_order_topology.html', part: 'VI', emoji: '📐', hue: 190,
          en: 'Incidence, Order & Polyhedral Topology', sr: 'Инциденција, распоред и топологија полиедара',
          keys: { en: 'Pasch · Euler genus · S² & RP² order breakdown', sr: 'Паш · Ојлеров род · пад распореда на S² и RP²' } },
        { file: '53_ehg_congruence_pencils_bundles.html', part: 'VI', emoji: '🪞', hue: 270,
          en: 'Congruence, Pencils & Bundles', sr: 'Подударност, праменови и снопови',
          keys: { en: 'Reflections · pencils & bundles · epicycles · higher dimensions', sr: 'Рефлексије · праменови и снопови · епицикли · више димензије' } },
        { file: '54_ehg_continuity_legendre_parallel.html', part: 'VI', emoji: '⚖️', hue: 40,
          en: 'Continuity, Legendre & 10 Parallel Postulates', sr: 'Непрекидност, Лежандр и 10 аксиома паралелности',
          keys: { en: 'Dedekind cuts · Saccheri · Playfair 10 equivalents · inversion', sr: 'Дедекиндови пресеци · Сакери · 10 лица Плејфера · инверзија' } },
        { file: '55_ehg_hyperbolic_horosphere.html', part: 'VI', emoji: '🌌', hue: 245,
          en: 'Hyperbolic Space, Horosphere & Lobachevsky', sr: 'Хиперболички простор, орисфера и Лобачевски',
          keys: { en: 'Defect area · Euclidean horosphere · Π(x) · Poincaré models', sr: 'Површина из дефекта · еуклидска орисфера · Π(x) · Поенкареови модели' } },
        { file: '56_ehg_exponential_map_curvatures.html', part: 'VI', emoji: '🧭', hue: 165,
          en: 'Exponential Map & Curvatures K ∈ {0, −1, +1}', sr: 'Експоненцијално пресликавање и K ∈ {0, −1, +1}',
          keys: { en: 'exp_p · Jacobi ODE · S² order vs hemisphere · Busemann', sr: 'exp_p · Јакобијева ЈДЈ · распоред на S² и хемисфери · Буземан' } }
    ];

    /* ------------------------------------------------------------------ UI strings */

    const I18N = {
        en: {
            htmlLang: 'en',
            site: 'Geometry, Flow & Topology Suite',
            tagline: 'Interactive Visualizer & Field Guide for Differential Geometry, Kinematics & Topology.',
            skip: 'Skip to content',
            menu: 'Open chapter list',
            langGroup: 'Language',
            filter: 'Filter chapters…',
            noMatch: 'No chapters match.',
            chapters: 'Chapters',
            onThisPage: 'On this page',
            prev: 'Previous',
            next: 'Next',
            readTime: (n) => `${n} min read`,
            sections: (n) => `${n} sections`,
            startReading: 'Start reading',
            masterPlan: 'Read the master plan',
            statChapters: (n) => `<b>${n}</b> chapters`,
            statParts: '<b>6</b> parts',
            statLangs: '<b>English</b> · <b lang="sr-Cyrl">Српски</b>',
            chapterCount: (n) => (n === 1 ? '1 chapter' : `${n} chapters`),
            missing: 'This chapter has not been translated into Serbian yet — showing the English original.',
            copied: 'Link copied',
            copyLink: 'Copy link to this section',
            toTop: 'Back to top',
            footer: 'Generated by Antigravity • Rendered with KaTeX & Marked',
            footerLang: 'Also available in Serbian (Cyrillic)'
        },
        sr: {
            htmlLang: 'sr-Cyrl',
            site: 'Геометрија, ток и топологија',
            tagline: 'Интерактивни визуелизатор и приручник за диференцијалну геометрију, кинематику и топологију.',
            skip: 'Пређи на садржај',
            menu: 'Отвори листу поглавља',
            langGroup: 'Језик',
            filter: 'Претражи поглавља…',
            noMatch: 'Нема поглавља која одговарају.',
            chapters: 'Поглавља',
            onThisPage: 'На овој страни',
            prev: 'Претходно',
            next: 'Следеће',
            readTime: (n) => `${n} мин читања`,
            sections: (n) => `${n} ${plural(n, 'одељак', 'одељка', 'одељака')}`,
            startReading: 'Почни читање',
            masterPlan: 'Погледај главни план',
            statChapters: (n) => `<b>${n}</b> ${plural(n, 'поглавље', 'поглавља', 'поглавља')}`,
            statParts: '<b>6</b> делова',
            statLangs: '<b lang="en">English</b> · <b>српски</b>',
            chapterCount: (n) => `${n} ${plural(n, 'поглавље', 'поглавља', 'поглавља')}`,
            missing: 'Ово поглавље још није преведено на српски — приказује се оригинал на енглеском.',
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
        info: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round"><circle cx="12" cy="12" r="9"/><path d="M12 11v5M12 8h.01"/></svg>'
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
    const chapterIndex = Math.max(0, CHAPTERS.findIndex((c) => c.file === pageFile));
    const chapter = CHAPTERS[chapterIndex];
    const isHome = chapter.file === 'index.html';

    const sources = {};
    document.querySelectorAll('script[type="text/markdown"]').forEach((el) => {
        const lang = el.dataset.lang || 'en';
        sources[lang] = el.textContent.replace(/^\n/, '').replace(/\s+$/, '');
    });

    const STORAGE_KEY = 'gft-lang';
    let lang = detectLanguage();

    function detectLanguage() {
        const q = new URLSearchParams(location.search).get('lang');
        if (q === 'en' || q === 'sr') return q;
        try {
            const s = localStorage.getItem(STORAGE_KEY);
            if (s === 'en' || s === 'sr') return s;
        } catch (e) { /* storage unavailable */ }
        const nav = (navigator.languages || [navigator.language || '']).join(',').toLowerCase();
        return /(^|,)sr\b/.test(nav) ? 'sr' : 'en';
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
            .replace(/(\d+)/g, (_, idx) => renderTex(math[+idx]))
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
        });

        root.querySelectorAll('svg').forEach((svg) => {
            const parent = svg.parentElement;
            if (parent && parent !== root && parent.tagName === 'DIV') parent.classList.add('figure');
            svg.setAttribute('role', 'img');
        });

        root.querySelectorAll('pre').forEach((pre) => pre.setAttribute('tabindex', '0'));

        root.querySelectorAll('blockquote').forEach((bq) => {
            const first = bq.firstElementChild;
            if (first && first.tagName === 'P' && /^\s*[“"„]/.test(first.textContent) && bq.children.length === 1) {
                bq.classList.add('quote');
            }
        });

        root.querySelectorAll('a[href]').forEach((a) => {
            const href = a.getAttribute('href');
            if (/^https?:\/\//.test(href)) { a.target = '_blank'; a.rel = 'noopener noreferrer'; }
        });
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
        document.documentElement.style.setProperty('--hue', chapter.hue);
        document.title = isHome ? `${s.site} — ${label(chapter)}` : `${label(chapter)} — ${s.site}`;

        shell.skip.textContent = s.skip;
        shell.menuBtn.setAttribute('aria-label', s.menu);
        shell.brand.href = hrefFor(CHAPTERS[0]);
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
            const current = c.file === chapter.file ? ' aria-current="page"' : '';
            const haystack = `${c.en} ${c.sr} ${c.keys.en} ${c.keys.sr}`.toLowerCase();
            return `<li data-search="${escapeHtml(haystack)}"><a class="side-link${extra || ''}" href="${hrefFor(c)}"${current} style="--hue:${c.hue}">` +
                `<span class="side-emoji" aria-hidden="true">${c.emoji}</span><span>${escapeHtml(label(c))}</span></a></li>`;
        };

        let html = `<div class="side-search">${ICON.search}<input type="search" placeholder="${escapeHtml(s.filter)}" aria-label="${escapeHtml(s.filter)}" autocomplete="off" spellcheck="false"><kbd aria-hidden="true">/</kbd></div>`;
        html += `<nav aria-label="${escapeHtml(s.chapters)}"><ul class="side-list">${link(CHAPTERS[0], ' side-home')}</ul>`;
        Object.keys(PARTS).forEach((p) => {
            const part = PARTS[p][lang];
            const items = CHAPTERS.filter((c) => c.part === p);
            html += `<div class="side-group"><div class="side-part"><b>${escapeHtml(part.label)}</b><span>${escapeHtml(part.title)}</span></div>` +
                `<ul class="side-list">${items.map((c) => link(c)).join('')}</ul></div>`;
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
        shell.sidebar.querySelectorAll('.side-group').forEach((g) => {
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
            const part = PARTS[chapter.part][lang];
            hero.innerHTML = `<span class="eyebrow"><span class="dot"></span>${escapeHtml(part.label)}` +
                `<span class="eyebrow-title">· ${escapeHtml(part.title)}</span></span>`;
            const first = article.firstElementChild;
            if (first && first.tagName === 'H1') {
                hero.appendChild(first);
                const next = article.firstElementChild;
                if (next && next.tagName === 'HR') next.remove();
            }
            const meta = el('div', { class: 'doc-meta' });
            const sections = article.querySelectorAll('h2').length;
            meta.innerHTML = `<span>${ICON.clock}${escapeHtml(s.readTime(readingMinutes(md)))}</span>` +
                (sections ? `<span>${ICON.list}${escapeHtml(s.sections(sections))}</span>` : '');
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
        const firstChapter = CHAPTERS[1];
        const hero = el('section', { class: 'home-hero' });
        hero.innerHTML =
            `<div><span class="eyebrow"><span class="dot"></span>${escapeHtml(label(chapter))}</span>` +
            `<h1>${escapeHtml(s.site)}</h1>` +
            `<p class="lead">${escapeHtml(s.tagline)}</p>` +
            `<div class="actions">` +
            `<a class="btn btn-primary" href="${hrefFor(firstChapter)}">${escapeHtml(s.startReading)} ${ICON.right}</a>` +
            `<a class="btn btn-ghost" href="#plan">${escapeHtml(s.masterPlan)} ${ICON.down}</a></div>` +
            `<div class="stats"><span>${s.statChapters(CHAPTERS.length - 1)}</span><span>${s.statParts}</span><span>${s.statLangs}</span></div></div>` +
            heroArt();
        return hero;
    }

    function chapterGrid() {
        const s = t();
        const wrap = el('section', { class: 'chapters', 'aria-label': s.chapters });
        let html = '';
        Object.keys(PARTS).forEach((p) => {
            const part = PARTS[p][lang];
            const items = CHAPTERS.filter((c) => c.part === p);
            html += `<div class="part-head"><span class="roman">${escapeHtml(part.label)}</span><h2>${escapeHtml(part.title)}</h2>` +
                `<span class="count">${escapeHtml(s.chapterCount(items.length))}</span></div><div class="card-grid">`;
            html += items.map((c) =>
                `<a class="ch-card" href="${hrefFor(c)}" style="--hue:${c.hue}">` +
                `<span class="ch-icon" aria-hidden="true">${c.emoji}</span>` +
                `<span class="ch-title">${escapeHtml(label(c))}</span>` +
                `<span class="ch-keys">${escapeHtml(c.keys[lang] || c.keys.en)}</span></a>`).join('');
            html += '</div>';
        });
        wrap.innerHTML = html;
        return wrap;
    }

    function pager() {
        const s = t();
        const nav = el('nav', { class: 'pager', 'aria-label': `${s.prev} / ${s.next}` });
        const prev = CHAPTERS[chapterIndex - 1];
        const next = CHAPTERS[chapterIndex + 1];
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
            if (target) target.scrollIntoView({ behavior: 'instant', block: 'start' });
        };
        requestAnimationFrame(jump);
        if (document.fonts && document.fonts.ready) document.fonts.ready.then(jump);
    }
})();

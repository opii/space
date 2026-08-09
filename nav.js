/**
 * Centralized Navigation Bar Component
 * Single source of truth for top tabs across all suite HTML documents.
 * Organized into Part I (Geometry, Topology & Physics) and Part II (AI & Deep Learning Discoveries).
 */
document.addEventListener("DOMContentLoaded", function() {
    const navSections = [
        {
            title: "PART I: GEOMETRY, TOPOLOGY & PHYSICS",
            badgeClass: "badge-math",
            items: [
                { href: 'index.html', label: '📖 Master Textbook Plan' },
                { href: '02_poincare_curves.html', label: '🌐 Poincaré Models & Drawings' },
                { href: '03_pursuit_geometry.html', label: '🐺 Pursuit & Jacobi Fields' },
                { href: '05_fractals.html', label: '🌀 Fractals' },
                { href: '06_gauss_bonnet.html', label: '🌶️ Gauss-Bonnet' },
                { href: '07_thurston_geometries.html', label: '📐 Thurston 8' },
                { href: '08_perelman_poincare.html', label: '🌌 Perelman & Poincaré' },
                { href: '09_map_coloring.html', label: '🎨 Map Coloring & 4-Color' },
                { href: '10_topological_gluing.html', label: '🧵 Topological Gluing & Surgery' },
                { href: '11_schwarzschild_kerr_relativity.html', label: '🌌 Schwarzschild & Kerr GR' },
                { href: '12_pulsars_kerr_observables.html', label: '⚡ Pulsars & Kerr Observables' },
                { href: '13_spin_orbit_coupling.html', label: '⚛️ Spin-Orbit Coupling' },
                { href: '14_string_theory_dimensions.html', label: '🎻 String Theory & Dimensions' },
                { href: '15_fields_medal_laureates.html', label: '🏅 Fields Medal Laureates' },
                { href: '17_lagrangian_mechanics_inertia.html', label: '⚙️ Lagrangian Mechanics & Inertia' },
                { href: '18_hamiltonian_quantum_transition.html', label: '🌌 Hamiltonian & Quantum Transition' },
                { href: '19_many_particle_born_oppenheimer.html', label: '🧬 Many-Particle & Born-Oppenheimer' }
            ]
        },
        {
            title: "PART II: AI & DEEP LEARNING DISCOVERIES",
            badgeClass: "badge-ai",
            items: [
                { href: '04_ai_calculus_adam.html', label: '⚡ Calculus & ADAM Optimizer' },
                { href: '16_ai_deep_learning_geometry.html', label: '🤖 CNNs & Latent Geometry' }
            ]
        }
    ];

    const currentPath = window.location.pathname;
    let currentFile = currentPath.substring(currentPath.lastIndexOf('/') + 1);
    if (!currentFile || currentFile === '/') {
        currentFile = 'index.html';
    }

    const container = document.getElementById('tab-nav');
    if (!container) return;

    // Inject custom badge CSS if not already present
    if (!document.getElementById('nav-section-style')) {
        const style = document.createElement('style');
        style.id = 'nav-section-style';
        style.textContent = `
            .nav-section-divider {
                width: 100%;
                display: flex;
                align-items: center;
                justify-content: center;
                margin: 0.75rem 0 0.4rem 0;
            }
            .nav-section-badge {
                font-family: 'Outfit', sans-serif;
                font-size: 0.7rem;
                font-weight: 800;
                letter-spacing: 0.08em;
                text-transform: uppercase;
                padding: 0.25rem 0.75rem;
                border-radius: 999px;
                border: 1px solid rgba(255, 255, 255, 0.1);
            }
            .badge-math {
                background: linear-gradient(135deg, rgba(56, 189, 248, 0.15), rgba(168, 85, 247, 0.15));
                color: #38bdf8;
                border-color: rgba(56, 189, 248, 0.3);
            }
            .badge-ai {
                background: linear-gradient(135deg, rgba(236, 72, 153, 0.2), rgba(251, 191, 36, 0.2));
                color: #ec4899;
                border-color: rgba(236, 72, 153, 0.4);
            }
            .tab-btn.ai-tab {
                border-color: rgba(236, 72, 153, 0.25);
            }
            .tab-btn.ai-tab.active {
                background: linear-gradient(135deg, rgba(236, 72, 153, 0.25), rgba(251, 191, 36, 0.25));
                border-color: #ec4899;
                color: #ec4899;
                box-shadow: 0 0 15px rgba(236, 72, 153, 0.3);
            }
        `;
        document.head.appendChild(style);
    }

    container.innerHTML = navSections.map(section => {
        const titleMarkup = `<div class="nav-section-divider"><span class="nav-section-badge ${section.badgeClass}">${section.title}</span></div>`;
        const buttonsMarkup = section.items.map(item => {
            const isActive = (currentFile === item.href);
            const activeClass = isActive ? ' active' : '';
            const aiClass = section.badgeClass === 'badge-ai' ? ' ai-tab' : '';
            return `<a href="${item.href}" class="tab-btn${aiClass}${activeClass}">${item.label}</a>`;
        }).join('\n                ');
        return `${titleMarkup}\n                ${buttonsMarkup}`;
    }).join('\n');
});

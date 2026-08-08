/**
 * Centralized Navigation Bar Component
 * Single source of truth for top tabs across all suite HTML documents.
 */
document.addEventListener("DOMContentLoaded", function() {
    const navItems = [
        { href: 'index.html', label: '📖 Master Textbook Plan' },
        { href: '02_poincare_curves.html', label: '🌐 Poincaré Models & Drawings' },
        { href: '03_pursuit_geometry.html', label: '🐺 Pursuit & Jacobi Fields' },
        { href: '04_ai_calculus_adam.html', label: '✨ Machine Learning & ADAM' },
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
        { href: '15_fields_medal_laureates.html', label: '🏅 Fields Medal Laureates' }
    ];

    const currentPath = window.location.pathname;
    let currentFile = currentPath.substring(currentPath.lastIndexOf('/') + 1);
    if (!currentFile || currentFile === '/') {
        currentFile = 'index.html';
    }

    const container = document.getElementById('tab-nav');
    if (!container) return;

    container.innerHTML = navItems.map(item => {
        const isActive = (currentFile === item.href);
        const activeClass = isActive ? ' active' : '';
        return `<a href="${item.href}" class="tab-btn${activeClass}">${item.label}</a>`;
    }).join('\n                ');
});

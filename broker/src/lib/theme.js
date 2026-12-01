// static/lib/theme.js — dual-palette theme system (whither-330 dark + parchment light)

import { createContext } from 'preact';
import { useContext } from 'preact/hooks';

export const DARK = {
    bg:       '#1e2019',
    bgRaised: '#272a21',
    bgCard:   '#2e3227',
    bgInput:  '#22251d',
    fg:       '#e8d5b5',
    fgMuted:  '#9a8a6e',
    fgDim:    '#6b5f4a',
    accent:   '#d4bc7c',
    accentBright: '#e8d297',
    gold:     '#c9a554',
    green:    '#7ea87a',
    olive:    '#97976d',
    salmon:   '#c4836b',
    brown:    '#3d3a2e',
    brownLight: 'rgba(61, 58, 46, 0.6)',
    annotationBg: 'rgba(30, 32, 25, 0.75)',
    teal:     '#6ba3a0',
    slate:    '#7a8eb0',
    plum:     '#a07eb0',
};

export const LIGHT = {
    bg:       '#fafaf7',
    bgRaised: '#f0f0ec',
    bgCard:   '#e8e8e3',
    bgInput:  '#fcfcfa',
    fg:       '#1c1c1a',
    fgMuted:  '#58584f',
    fgDim:    '#8a8a80',
    accent:   '#866a18',
    accentBright: '#9e7d1c',
    gold:     '#76600f',
    green:    '#357a3a',
    olive:    '#5c6228',
    salmon:   '#bf3d2a',
    brown:    '#dbdbd6',
    brownLight: 'rgba(190, 190, 180, 0.5)',
    annotationBg: 'rgba(250, 250, 247, 0.88)',
    teal:     '#2a7a76',
    slate:    '#4a6a8e',
    plum:     '#6a4a8e',
};

// Static fallback (used during initial render before context is available)
export const C = DARK;

export const ThemeContext = createContext('dark');

export function useThemeColors() {
    const theme = useContext(ThemeContext);
    const colors = theme === 'dark' ? DARK : LIGHT;

    const PLOTLY_LAYOUT = {
        paper_bgcolor: 'rgba(0,0,0,0)',
        plot_bgcolor:  'rgba(0,0,0,0)',
        font: { color: colors.fg, family: "'DM Mono', 'SF Mono', monospace", size: 12 },
        margin: { l: 48, r: 20, t: 40, b: 48 },
        hoverlabel: {
            bgcolor: colors.bgRaised,
            bordercolor: colors.brown,
            font: { color: colors.fg, family: "'DM Mono', 'SF Mono', monospace", size: 12 },
        },
    };

    const PLOTLY_AXIS = {
        gridcolor:     theme === 'dark' ? 'rgba(61, 58, 46, 0.3)' : 'rgba(180, 174, 160, 0.4)',
        zerolinecolor: colors.brown,
        tickfont:      { color: colors.fgDim, size: 10, family: "'DM Mono', monospace" },
        titlefont:     { color: colors.fgDim, family: "'DM Mono', monospace" },
    };

    return { C: colors, PLOTLY_LAYOUT, PLOTLY_AXIS, theme };
}

export function assetColor(ac, colors = DARK) {
    const map = {
        US:             colors.accent,
        Developed_Intl: colors.salmon,
        Emerging:       colors.green,
        Bonds:          colors.olive,
        Other:          colors.fgDim,
    };
    return map[ac] || colors.fgMuted;
}

export function hexToRgba(hex, alpha) {
    const r = parseInt(hex.slice(1, 3), 16);
    const g = parseInt(hex.slice(3, 5), 16);
    const b = parseInt(hex.slice(5, 7), 16);
    return `rgba(${r},${g},${b},${alpha})`;
}

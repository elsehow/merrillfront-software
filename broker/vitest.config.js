import { defineConfig } from 'vitest/config';
import preact from '@preact/preset-vite';

export default defineConfig({
  plugins: [preact()],
  resolve: {
    alias: {
      react: 'preact/compat',
      'react-dom/test-utils': 'preact/test-utils',
      'react-dom': 'preact/compat',
      'react/jsx-runtime': 'preact/jsx-runtime',
    },
  },
  test: {
    include: ['tests/static/**/*.test.{js,jsx}'],
    environment: 'jsdom',
    server: {
      // Force vitest to transform TanStack Query through vite (which respects
      // the react→preact/compat alias) instead of loading the cjs build.
      deps: {
        inline: [/@tanstack/],
      },
    },
  },
});

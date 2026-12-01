import { defineConfig } from 'vite';
import preact from '@preact/preset-vite';
import { readFileSync } from 'node:fs';

const fontLicenses = {
  name: 'bundled-font-licenses',
  generateBundle() {
    for (const font of ['dm-mono', 'instrument-serif']) {
      this.emitFile({ type: 'asset', fileName: `font-licenses/${font}.txt`,
        source: readFileSync(new URL(`./node_modules/@fontsource/${font}/LICENSE`, import.meta.url), 'utf8') });
    }
  },
};

export default defineConfig({
  plugins: [preact(), fontLicenses],
  build: {
    outDir: 'static/dist',
    emptyDirBeforeWrite: true,
    rollupOptions: {
      input: { portfolio: 'index.html' },
    },
  },
  server: {
    host: '127.0.0.1',
    proxy: {
      '/api': process.env.IBKR_API_URL ?? 'http://127.0.0.1:5050',
    },
  },
});

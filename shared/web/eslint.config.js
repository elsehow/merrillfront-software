// Flat ESLint config: typescript-eslint recommended (untyped — the type-checked
// variant needs a project service pass and is slow; tsc -b covers types) +
// react-hooks recommended. dist/ is build output.
import tseslint from "typescript-eslint";
import reactHooks from "eslint-plugin-react-hooks";

export default tseslint.config(
  { ignores: ["dist/"] },
  tseslint.configs.recommended,
  reactHooks.configs.flat.recommended,
  {files: ["src/planning/**/*.{js,jsx}"], languageOptions: {parserOptions: {ecmaFeatures: {jsx: true}}}},
);

import "@fontsource/dm-sans/latin-400.css";
import "@fontsource/dm-sans/latin-500.css";
import "@fontsource/dm-sans/latin-600.css";
import "@fontsource/dm-sans/latin-700.css";
import "@fontsource/instrument-serif/latin-400.css";
import "@fontsource/instrument-serif/latin-400-italic.css";
import React from "react";
import ReactDOM from "react-dom/client";
import PlanningApp from "./planning/PlanningApp.jsx";

ReactDOM.createRoot(document.getElementById("root")!).render(
  <React.StrictMode><PlanningApp /></React.StrictMode>,
);

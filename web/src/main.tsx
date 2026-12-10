import { createRoot } from "react-dom/client";
import { ReactFlowProvider } from "@xyflow/react";
import "@xyflow/react/dist/style.css";
import "katex/dist/katex.min.css";
import "./style.css";
import { Component, type ReactNode } from "react";
import App from "./App";

// A failure in one component shows a message instead of a blank page.
class Boundary extends Component<{ children: ReactNode }, { error: Error | null }> {
  state = { error: null as Error | null };
  static getDerivedStateFromError(error: Error) {
    return { error };
  }
  render() {
    if (this.state.error)
      return (
        <div style={{ padding: 20 }}>
          <h3>Something on this page failed to render.</h3>
          <pre>{String(this.state.error)}</pre>
          <button onClick={() => location.reload()}>Reload</button>
        </div>
      );
    return this.props.children;
  }
}

createRoot(document.getElementById("root")!).render(
  <Boundary>
    <ReactFlowProvider>
      <App />
    </ReactFlowProvider>
  </Boundary>,
);

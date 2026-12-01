import { cloneElement } from 'preact';
import { createPortal } from 'preact/compat';
import { useEffect, useRef, useState } from 'preact/hooks';
import { autoUpdate, computePosition, flip, offset, shift } from '@floating-ui/dom';

/**
 * Rich hover tooltip. Wraps a single DOM-element child (the trigger) and
 * portals the content to <body>, positioned by @floating-ui/dom — so it
 * never clips inside overflow containers and can hold arbitrary JSX.
 *
 * @param {{
 *   content: import('preact').ComponentChildren,
 *   children: import('preact').VNode,
 *   placement?: import('@floating-ui/dom').Placement,
 *   maxWidth?: number,
 * }} props
 */
export function Tooltip({ content, children, placement = 'bottom', maxWidth = 340 }) {
  const triggerRef = useRef(null);
  const tipRef = useRef(null);
  const [open, setOpen] = useState(false);

  useEffect(() => {
    if (!open) return;
    const trigger = triggerRef.current;
    const tip = tipRef.current;
    if (!trigger || !tip) return;
    return autoUpdate(trigger, tip, () => {
      computePosition(trigger, tip, {
        placement,
        strategy: 'fixed',
        middleware: [offset(8), flip(), shift({ padding: 8 })],
      }).then(({ x, y }) => {
        Object.assign(tip.style, { left: `${x}px`, top: `${y}px` });
      });
    });
  }, [open, placement]);

  const trigger = cloneElement(children, {
    ref: triggerRef,
    onMouseEnter: () => setOpen(true),
    onMouseLeave: () => setOpen(false),
    onFocus: () => setOpen(true),
    onBlur: () => setOpen(false),
  });

  return (
    <>
      {trigger}
      {open && createPortal(
        <div class="tt" ref={tipRef} role="tooltip" style={{ maxWidth: `${maxWidth}px` }}>
          {content}
        </div>,
        document.body,
      )}
    </>
  );
}

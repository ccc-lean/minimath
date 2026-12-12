/* 互動電子書：Lean 程式逐行解說
   機制：
   - 每塊 Lean 程式的每一行都包在 <span class="code-line" data-tip="解說">。
   - 滑鼠移到某行（或鍵盤 focus、或觸控點按），該行高亮，旁邊浮現
     解說框 #line-tip，內容就是那一行的 data-tip。
   - 解說框 position:fixed、pointer-events:none，永遠搶不走滑鼠，
     所以不會有「框蓋住該行 → 以為滑鼠離開 → 框收起」的閃動；
     滑鼠在行與行之間移動時直接換內容，不先收起再打開。
   - 觸控：點一行顯示解說（釘住），點同一行或點別處收起；Esc 收起。
*/
(function () {
  "use strict";

  var tip = document.getElementById("line-tip");
  var current = null;   // 目前顯示解說的那一行
  var tapped = null;    // 觸控/點按釘住的那一行

  function position(el) {
    var r = el.getBoundingClientRect();
    var margin = 10;
    // 先量解說框尺寸（此時已填內容並顯示，但可能還在舊位置）
    var tw = tip.offsetWidth;
    var th = tip.offsetHeight;
    var vw = window.innerWidth;
    var vh = window.innerHeight;
    // 水平：對齊該行左緣，夾在視窗內
    var left = Math.max(margin, Math.min(r.left, vw - tw - margin));
    // 垂直：優先放在該行下方；下方不夠就放上方；都不夠就夾住
    var top = r.bottom + 6;
    if (top + th > vh - margin) top = r.top - th - 6;
    top = Math.max(margin, Math.min(top, vh - th - margin));
    tip.style.left = left + "px";
    tip.style.top = top + "px";
  }

  function show(el) {
    if (current === el && tip.classList.contains("show")) return;
    if (current) current.classList.remove("line-on");
    current = el;
    el.classList.add("line-on");
    tip.textContent = el.getAttribute("data-tip") || "";
    tip.classList.add("show");
    tip.setAttribute("aria-hidden", "false");
    position(el);
  }

  function hide() {
    if (current) current.classList.remove("line-on");
    current = null;
    tapped = null;
    tip.classList.remove("show");
    tip.setAttribute("aria-hidden", "true");
  }

  document.querySelectorAll(".code-line[data-tip]").forEach(function (el) {
    el.addEventListener("mouseenter", function () { show(el); });
    el.addEventListener("focus", function () { show(el); });
    el.addEventListener("blur", function () {
      if (!tapped && current === el) hide();
    });
    el.addEventListener("click", function (ev) {
      ev.stopPropagation();
      if (tapped === el) { hide(); }
      else { tapped = el; show(el); }
    });
  });

  // 滑鼠離開整塊程式才收起（行間移動不收，避免閃動）；
  // 若是點按釘住的，滑鼠離開不收，要點別處/Esc 才收。
  document.querySelectorAll(".lean-block pre").forEach(function (pre) {
    pre.addEventListener("mouseleave", function () {
      if (!tapped) hide();
    });
  });

  document.addEventListener("click", function () { if (tapped) hide(); });
  document.addEventListener("keydown", function (ev) {
    if (ev.key === "Escape") hide();
  });
  // 真的捲動時：該行還在畫面內就跟著重新定位，捲出畫面就收起。
  // 注意瀏覽器有時會發 scrollY 沒變的 scroll 事件（例如 scrollIntoView
  // 到同一位置、scroll anchoring），那種要忽略，否則框會剛出現就被收掉。
  var lastScrollY = window.scrollY;
  window.addEventListener("scroll", function () {
    var y = window.scrollY;
    if (Math.abs(y - lastScrollY) < 2) return;
    lastScrollY = y;
    if (!current) return;
    var r = current.getBoundingClientRect();
    if (r.bottom < 0 || r.top > window.innerHeight) hide();
    else position(current);
  }, { passive: true });
  window.addEventListener("resize", function () {
    if (current) position(current);
  });

  // Mermaid：若載入成功就渲染；失敗時保留原始文字，不讓整頁壞掉。
  function initMermaid() {
    if (window.mermaid) {
      try {
        window.mermaid.initialize({ startOnLoad: true, theme: "default", securityLevel: "loose" });
      } catch (e) {
        console.warn("Mermaid 初始化失敗：", e);
      }
    }
  }

  // KaTeX 自動渲染：$$...$$ 顯示、$...$ 行內。
  function initKaTeX() {
    if (window.renderMathInElement) {
      try {
        window.renderMathInElement(document.body, {
          delimiters: [
            { left: "$$", right: "$$", display: true },
            { left: "$", right: "$", display: false }
          ],
          throwOnError: false
        });
      } catch (e) {
        console.warn("KaTeX 渲染失敗：", e);
      }
    }
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", function () { initKaTeX(); initMermaid(); });
  } else {
    initKaTeX();
    initMermaid();
  }
})();

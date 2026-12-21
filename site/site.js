/* FLTspeedrun: leaderboard tabs and chart tooltips. Optional: without this script
   the page is complete, with every leaderboard shown one after the other.
   Record text reaches the DOM only through textContent. */
(function () {
  'use strict';

  var STORE = 'fltspeedrun.board';

  function each(list, fn) { Array.prototype.forEach.call(list, fn); }

  function own(obj, key) { return Object.prototype.hasOwnProperty.call(obj, key); }

  /* ---- leaderboard tabs ---------------------------------------------------- */

  function setupTabs() {
    var root = document.querySelector('[data-tabs]');
    var list = root && root.querySelector('[role="tablist"]');
    if (!list) { return; }
    var tabs = Array.prototype.slice.call(list.querySelectorAll('[role="tab"]'));
    var ids = [];
    var panels = {};
    var fallback = null;
    tabs.forEach(function (tab) {
      var id = tab.getAttribute('aria-controls');
      var panel = id ? document.getElementById(id) : null;
      if (!panel || own(panels, id)) { return; }
      ids.push(id);
      panels[id] = panel;
      if (tab.getAttribute('aria-selected') === 'true') { fallback = id; }
    });
    /* Markup this script does not understand: leave every board on show. */
    if (!ids.length || ids.length !== tabs.length) { return; }

    function fragment() {
      try { return decodeURIComponent(window.location.hash.slice(1)); } catch (err) { return ''; }
    }

    /* #main, and #main-17 (the row of entry 17 on that board), select the board main. */
    function boardOf(name) {
      for (var i = 0; i < ids.length; i++) {
        if (name === ids[i] || name.indexOf(ids[i] + '-') === 0) { return ids[i]; }
      }
      return null;
    }

    function stored() {
      try {
        var id = window.localStorage.getItem(STORE);
        return id && own(panels, id) ? id : null;
      } catch (err) { return null; }
    }

    function remember(id) {
      try { window.localStorage.setItem(STORE, id); } catch (err) { /* private mode, file:// */ }
    }

    function select(id) {
      tabs.forEach(function (tab, i) {
        var on = ids[i] === id;
        tab.setAttribute('aria-selected', on ? 'true' : 'false');
        tab.tabIndex = on ? 0 : -1;
        panels[ids[i]].hidden = !on;
      });
    }

    function choose(id) {
      select(id);
      remember(id);
      try { window.history.replaceState(null, '', '#' + id); } catch (err) { /* file:// */ }
    }

    /* Follow the fragment of the address, if it names a board or one of its records. */
    function follow() {
      var name = fragment();
      var id = boardOf(name);
      if (!id) { return false; }
      select(id);
      remember(id);
      /* A panel keeps the toggle in view above it: see scroll-margin in style.css. */
      var target = document.getElementById(name);
      if (target && target.scrollIntoView) { target.scrollIntoView(); }
      return true;
    }

    tabs.forEach(function (tab, i) {
      var panel = panels[ids[i]];
      panel.setAttribute('role', 'tabpanel');
      panel.setAttribute('aria-labelledby', tab.id);
      tab.addEventListener('click', function () { choose(ids[i]); });
      tab.addEventListener('keydown', function (event) {
        var j;
        if (event.key === 'ArrowRight') { j = (i + 1) % tabs.length; }
        else if (event.key === 'ArrowLeft') { j = (i + tabs.length - 1) % tabs.length; }
        else if (event.key === 'Home') { j = 0; }
        else if (event.key === 'End') { j = tabs.length - 1; }
        else { return; }
        event.preventDefault();
        tabs[j].focus();
        choose(ids[j]);
      });
    });
    window.addEventListener('hashchange', follow);

    root.classList.add('tabbed');
    list.hidden = false;
    if (!follow()) { select(stored() || fallback || ids[0]); }
  }

  /* ---- chart tooltips ------------------------------------------------------ */

  function setupChart(chart, rows) {
    var tip = chart.querySelector('.tip');
    var svgs = chart.querySelectorAll('svg');
    if (!tip || !svgs.length) { return; }
    var current = -1;

    function snaps(svg) {
      return (svg.getAttribute('data-snaps') || '').split(' ').map(Number);
    }

    function visibleSvg() {
      for (var i = 0; i < svgs.length; i++) {
        if (svgs[i].getBoundingClientRect().width > 0) { return svgs[i]; }
      }
      return null;
    }

    function setAll(svg, selector, attrs) {
      each(svg.querySelectorAll(selector), function (node) {
        Object.keys(attrs).forEach(function (key) { node.setAttribute(key, attrs[key]); });
      });
    }

    function fillTip(entry) {
      while (tip.firstChild) { tip.removeChild(tip.firstChild); }
      entry.forEach(function (row, k) {
        if (!row || typeof row !== 'object') { return; }
        var line = document.createElement('div');
        line.className = k ? 'tip-row' : 'tip-row tip-first';
        var slot = row.s;
        if (typeof slot === 'number' && slot >= 1 && slot <= 8 && slot % 1 === 0) {
          var key = document.createElement('span');
          key.className = 'key slot-' + slot;
          line.appendChild(key);
        }
        if (row.b) {
          var strong = document.createElement('strong');
          strong.textContent = String(row.b);
          line.appendChild(strong);
        }
        if (row.t) {
          var text = document.createElement('span');
          text.textContent = (row.b ? ' ' : '') + String(row.t);
          line.appendChild(text);
        }
        tip.appendChild(line);
      });
    }

    function hide() {
      each(svgs, function (svg) {
        setAll(svg, '.crosshair, .halo', { visibility: 'hidden' });
      });
      tip.hidden = true;
      current = -1;
    }

    function show(index) {
      var svg = visibleSvg();
      if (!svg) { return; }
      var xs = snaps(svg);
      index = Math.max(0, Math.min(rows.length - 1, xs.length - 1, index));
      var entry = rows[index];
      if (!Array.isArray(entry) || !isFinite(xs[index])) { return; }
      var x = xs[index];
      var top = Infinity;
      setAll(svg, '.halo', { visibility: 'hidden' });
      setAll(svg, '.crosshair', { x1: x, x2: x, visibility: 'visible' });
      each(svg.querySelectorAll('.pt[data-i="' + index + '"]'), function (pt) {
        var cy = Number(pt.getAttribute('cy'));
        setAll(svg, '.halo[data-s="' + Number(pt.getAttribute('data-s')) + '"]',
               { cx: pt.getAttribute('cx'), cy: cy, visibility: 'visible' });
        top = Math.min(top, cy);
      });
      var box = svg.viewBox.baseVal;
      if (top === Infinity) { top = box.height / 2; }
      fillTip(entry);
      tip.hidden = false;

      var s = svg.getBoundingClientRect();
      var c = chart.getBoundingClientRect();
      var px = s.left - c.left + x * s.width / box.width;
      var py = s.top - c.top + top * s.height / box.height;
      var w = tip.offsetWidth;
      var h = tip.offsetHeight;
      /* Records only ever improve, so the lines fall from left to right:
         the space above and to the right of a point is free of them,
         and so is the space below and to the left. */
      var left;
      var y;
      if (px + 14 + w <= c.width) {
        left = px + 14;
        y = Math.max(0, py - h - 12);
      } else if (px - 14 - w >= 0) {
        left = px - 14 - w;
        y = Math.min(py + 12, c.height - h);
      } else {
        left = Math.max(0, Math.min(px - w / 2, c.width - w));
        y = py - h - 14;
        if (y < 0) { y = py + 14; }
      }
      tip.style.left = left + 'px';
      tip.style.top = y + 'px';
      current = index;
    }

    function nearest(svg, clientX) {
      var s = svg.getBoundingClientRect();
      var x = (clientX - s.left) * svg.viewBox.baseVal.width / s.width;
      var xs = snaps(svg);
      var best = 0;
      var distance = Infinity;
      for (var i = 0; i < xs.length; i++) {
        var d = Math.abs(xs[i] - x);
        if (d < distance) { distance = d; best = i; }
      }
      return best;
    }

    each(svgs, function (svg) {
      /* The native <title> tooltips are the no-script fallback. */
      each(svg.querySelectorAll('.pt title'), function (title) { title.remove(); });
      function track(event) { show(nearest(svg, event.clientX)); }
      svg.addEventListener('pointermove', track);
      svg.addEventListener('pointerdown', track);
      svg.addEventListener('pointerleave', function (event) {
        if (event.pointerType === 'mouse' && document.activeElement !== chart) { hide(); }
      });
    });

    document.addEventListener('pointerdown', function (event) {
      if (!chart.contains(event.target)) { hide(); }
    });

    chart.tabIndex = 0;
    chart.setAttribute('role', 'group');
    chart.setAttribute('aria-label', chart.getAttribute('data-help') || '');
    chart.addEventListener('focus', function () {
      if (current < 0) { show(rows.length - 1); }
    });
    chart.addEventListener('blur', hide);
    chart.addEventListener('keydown', function (event) {
      var target = current < 0 ? rows.length - 1 : current;
      if (event.key === 'ArrowLeft') { target -= 1; }
      else if (event.key === 'ArrowRight') { target += 1; }
      else if (event.key === 'Home') { target = 0; }
      else if (event.key === 'End') { target = rows.length - 1; }
      else if (event.key === 'Escape') { hide(); return; }
      else { return; }
      event.preventDefault();
      show(target);
    });
  }

  function setupCharts() {
    var island = document.getElementById('chart-data');
    var data;
    try {
      data = JSON.parse(island.textContent);
    } catch (err) {
      return;
    }
    var charts = data && typeof data === 'object' ? data.charts : null;
    if (!charts || typeof charts !== 'object') { return; }
    each(document.querySelectorAll('.chart'), function (chart) {
      var key = chart.getAttribute('data-chart');
      var rows = key && own(charts, key) ? charts[key] : null;
      if (Array.isArray(rows) && rows.length) { setupChart(chart, rows); }
    });
  }

  setupTabs();
  setupCharts();
})();

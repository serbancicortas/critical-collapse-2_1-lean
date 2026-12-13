module

public import CriticalCollapse.Proofs.AxcLip.CutoffMonotonicity

@[expose] public section

namespace CriticalCollapse.AxcEU2

open AxcLip

/-- Analytic cutoff with exactly the parameter scope in GT-AXC#existence
and GT-AXC#uniqueness, CTMAIN-ORDER §B.4 L.283-L.289 and §B.5 L.347.
The supplied edge interval is a separate domain cap, not an analytic
constant dependence. The factor 1 is already one of the source's caps. -/
noncomputable def analyticCutoff (a b E₀ L PiBound G : ℝ) : ℝ :=
  etaL 1 a b E₀ L PiBound G

/-- Graph node GT-AXC#existence / GT-AXC#uniqueness (CTMAIN-ORDER
§B.4 L.289): the source cutoff is exactly the minimum of the edge-domain
length and the analytic cutoff depending only on the recorded constants. -/
theorem etaL_eq_min_analytic (ηe a b E₀ L PiBound G : ℝ) :
    etaL ηe a b E₀ L PiBound G = min ηe (analyticCutoff a b E₀ L PiBound G) := by
  simp only [analyticCutoff, etaL, ← min_assoc, min_self]

/-- Graph node GT-AXC#existence / GT-AXC#uniqueness (CTMAIN-ORDER
§B.4 L.289): admissibility separates the edge-domain condition from the
analytic smallness condition, making the stated constant scope explicit. -/
theorem le_etaL_iff {η ηe a b E₀ L PiBound G : ℝ} :
    η ≤ etaL ηe a b E₀ L PiBound G ↔
      η ≤ ηe ∧ η ≤ analyticCutoff a b E₀ L PiBound G := by
  rw [etaL_eq_min_analytic, le_min_iff]

/-- Graph node GT-AXC#existence / GT-AXC#uniqueness (CTMAIN-ORDER
§B.4 L.283-L.289): the analytic cutoff is positive for positive data
parameters and source upper bounds, independently of the edge length. -/
theorem analyticCutoff_pos {a b E₀ L PiBound G : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hE : 0 < E₀) (hL : 0 < L)
    (hP : 0 < PiBound) (hG : 0 < G) : 0 < analyticCutoff a b E₀ L PiBound G :=
  etaL_pos (by norm_num) ha hb hE hL hP hG

/-- Graph node GT-AXC#uniqueness (CTMAIN-ORDER §B.5 L.347,L.358,
review C-4): the analytic cutoff is nonincreasing in every arbitrary
positive upper bound E0, PiHat and GHat. -/
theorem analyticCutoff_antitone {a b L E E' P P' G G' : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (hE : 0 < E)
    (hP : 0 < P) (hG : 0 < G) (hEE : E ≤ E') (hPP : P ≤ P') (hGG : G ≤ G') :
    analyticCutoff a b E' L P' G' ≤ analyticCutoff a b E L P G :=
  etaL_antitone_bounds ha hb hL hE hP hG hEE hPP hGG

end CriticalCollapse.AxcEU2

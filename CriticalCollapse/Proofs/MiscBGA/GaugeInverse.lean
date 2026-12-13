module

public import CriticalCollapse.Proofs.MiscBGA.Gauge
public import CriticalCollapse.Proofs.Model2.DiffeoOf

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set Filter Topology B0 DoubleNull

/-- Inverse-coordinate step for Graph node GT-35
: the actual H(V)=2r(u_in,V) has a C4
inverse on the closed image interval once positivity on the whole cone
is supplied. The derivatives at both endpoints are within derivatives.
This lemma does not assume an already constructed inverse chart. -/
theorem gt35_coneDiffeomorphism {n : ℕ} {uIn V0 : ℝ} {r : ℝ × ℝ → ℝ}
    (huIn : uIn < 0) (hV0 : 0 < V0)
    (hr : ContDiffOn ℝ 4 r (b0P n uIn V0))
    (hpos : ∀ V ∈ Icc (b0VGamma n uIn) V0,
      0 < partialV (b0P n uIn V0) r (uIn,V)) :
    IsIncrDiffeoOn 4 (fun V => 2*r (uIn,V))
      (Function.invFunOn (fun V => 2*r (uIn,V)) (Icc (b0VGamma n uIn) V0))
      (Icc (b0VGamma n uIn) V0)
      ((fun V => 2*r (uIn,V)) '' Icc (b0VGamma n uIn) V0) := by
  obtain ⟨hH,hHd⟩ := gt35_coneRegularity huIn hV0 hr
  have hlen : b0VGamma n uIn < V0 := (b0Vchart_neg huIn).trans hV0
  apply Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    ⟨b0VGamma n uIn,left_mem_Icc.mpr hlen.le,V0,right_mem_Icc.mpr hlen.le,hlen.ne⟩
    hH (by norm_num)
  intro V hV
  rw [hHd V hV]
  exact mul_pos (by norm_num) (hpos V hV)

/-- Inverse-endpoint step for Graph node GT-35
: the inverse centre coordinate tends to
the missing source endpoint from below. This follows from the actual
half-open diffeomorphism, rather than an additional endpoint hypothesis. -/
theorem gt35_inverseEndpoint {a b : ℝ} {f fi : ℝ → ℝ} {k : ℕ}
    (ha : a < 0) (hb : 0 < b)
    (h : IsIncrDiffeoOn k f fi (Ico a 0) (Ico 0 b)) :
    Tendsto fi (𝓝[<] b) (𝓝[<] 0) := by
  have he : ∀ᶠ s in 𝓝[<] b, s ∈ Ico 0 b := by
    filter_upwards [Ioo_mem_nhdsLT hb] with s hs using ⟨hs.1.le,hs.2⟩
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_order.mpr ⟨?_,?_⟩,he.mono fun s hs => (h.mapsTo_inv hs).2⟩
  · intro l hl
    let u := max (a/2) (l/2)
    have hu : u ∈ Ico a 0 := by
      exact ⟨(by linarith : a ≤ a/2).trans (le_max_left _ _),
        max_lt (by linarith) (by linarith)⟩
    have hlu : l < u := (by linarith : l < l/2).trans_le (le_max_right _ _)
    have hfb : f u < b := (h.mapsTo hu).2
    filter_upwards [he,Ioo_mem_nhdsLT hfb] with s hs hsu
    have hi := h.symm.strictMonoOn (h.mapsTo hu) hs hsu.1
    rw [h.leftInvOn hu] at hi
    exact hlu.trans hi
  · intro l hl
    filter_upwards [he] with s hs using ((h.mapsTo_inv hs).2.trans hl)

/-- Lapse-limit step for Graph node GT-35: after the actual inverse centre coordinate, a finite paper
lapse limit and divergent h' give zero model lapse. A fixed outgoing
coordinate contributes exactly its H' factor. Establishing the source
lapse bounds and h' asymptotics from the full propositions remains open. -/
theorem gt35_modelLapse_limit {a b L z : ℝ} {f fi Omega : ℝ → ℝ} {k : ℕ}
    (ha : a < 0) (hb : 0 < b)
    (h : IsIncrDiffeoOn k f fi (Ico a 0) (Ico 0 b))
    (hOmega : Tendsto Omega (𝓝[<] 0) (𝓝 L))
    (hd : Tendsto (derivWithin f (Ico a 0)) (𝓝[<] 0) atTop) :
    Tendsto (fun u => Omega (fi u)/(derivWithin f (Ico a 0) (fi u)*z))
      (𝓝[<] b) (𝓝 0) := by
  have hi := gt35_inverseEndpoint ha hb h
  have hquot := (hOmega.comp hi).div_atTop (hd.comp hi)
  simpa only [Function.comp_apply,div_div,mul_comm,zero_div] using hquot.div_const z

end CriticalCollapse.MiscBGA

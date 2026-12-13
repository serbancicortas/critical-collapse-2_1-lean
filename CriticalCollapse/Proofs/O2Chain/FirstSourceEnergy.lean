module

public import CriticalCollapse.Proofs.O2Chain.RadiusSource
public import CriticalCollapse.Proofs.O2Chain.RadiusProduct
public import CriticalCollapse.Proofs.O2Chain.PrintedSources
public import CriticalCollapse.Proofs.O2Chain.Smallness

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-MJ (RR-O2 §4.0--4.1): the actual printed J1
difference is summable. K3 and K4 are derived from the actual matching
data and C0/B4 clauses; only B3 is then used for the lapse product.
The coefficient and positive cone cutoff precede epsilon and the endpoints.
The explicit source clauses are not full predecessor hypotheses. -/
theorem o2Mj_firstSourceEnergy
    (n : ℕ) (hn : 4 ≤ n) (c Λ A B θ : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 4) :
    ∃ U > 0, ∃ C > 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ),
      ∀ a ∈ Ico (-U) 0, ∀ v : ℝ,
      a ≤ Elem.uEps ε → v < 0 → vCurve ((1 - ε) * c) Λ a ≤ v →
      v ≤ vCurve ((1 - ε) * c) Λ (Elem.uEps ε) →
      ∀ (D De : Set (ℝ × ℝ)) (Ω2 r φ Ω2e re φe : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 2 Λ D Ω2 r φ → IsDoubleNullSolution 2 Λ De Ω2e re φe →
      characteristicRegion ((1 - ε) * c) Λ a v ⊆ D →
      characteristicRegion ((1 - ε) * c) Λ a v ⊆ De →
      (∀ p ∈ characteristicRegion ((1 - ε) * c) Λ a v,
        0 < partialV D r p ∧ 0 < partialV De re p ∧
        partialV D r p ≤ B * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-(c ^ 2))) ∧
        Model2.renormLapse D Ω2 r p ≤ B * |p.1| ^ (-(2 : ℝ)) ∧
        |Real.log (Model2.renormLapse De Ω2e re p) - Real.log (Model2.renormLapse D Ω2 r p)| ≤
          A * ε * (1 + Real.log (1 / |p.1|)) ∧
        |Real.log (chartVPartial (1 / (2 * (1 - ((1 - ε) * c) ^ 2)))
            (((1 - ε) * c) ^ 2) De re p) - Real.log (chartVPartial n (c ^ 2) D r p)| ≤
          A * ε * (1 + Real.log (1 / |p.1|))) →
      (∀ s ∈ Icc a (uCurve ((1 - ε) * c) Λ v),
        |re (s, vCurve ((1 - ε) * c) Λ s) - r (s, vCurve ((1 - ε) * c) Λ s)| ≤
          B * ε * |s| ^ (3 : ℕ) ∧
        |r (s, vCurve ((1 - ε) * c) Λ s) - |s| / 2| ≤
          B * (|s| ^ (3 : ℕ) + |s| ^ (c ^ 2 + 2))) →
      (∫ s in a..uCurve ((1 - ε) * c) Λ v,
        |printedJ1 De Ω2e re ((1 - ε) * c) Λ (s, v) -
          printedJ1 D Ω2 r ((1 - ε) * c) Λ (s, v)|) ≤
        C * ε * |a| ^ (1 + c ^ 2 - θ) := by
  obtain ⟨Ur, hUr, Cr, hCr, hradius⟩ := o2Mj_radiusSource n hn c Λ A B hΛ hc hA hB
  obtain ⟨Ug, hUg, hgeometry⟩ := o2C2w_stripGeometry n hn c Λ hΛ hc
  let U := min Ur Ug
  let H := 1 + 5 * (Real.log 4 + |Real.log (|Λ|)|) + 3 * Real.log 2
  let Bp := B + Cr
  let Dp := Cr * θ⁻¹
  let P := Real.exp (A * H) * (A * Bp ^ 2 * θ⁻¹ + Bp * Dp)
  let C := |Λ| * P / (1 + c ^ 2 - θ) + 1
  have hq := o2J2_positiveGap n hn c hc
  have hgain : 0 < 1 + c ^ 2 - θ := by linarith [hq.1]
  have hH : 0 ≤ H := by
    have : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
    have : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    dsimp [H]; positivity
  have hBp : 0 ≤ Bp := by dsimp [Bp]; positivity
  have hDp : 0 ≤ Dp := by dsimp [Dp]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨U, lt_min hUr hUg, C, hC, ?_⟩
  intro ε hε a ha v haε hv hstart hterminal D De Ω2 r φ Ω2e re φe
    hSol hSole hsub hsube hpoint hdata
  have hε0 : 0 ≤ ε := hε.1.le
  have hce : 0 < ((1 - ε) * c) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith [hε.2])) (by linarith [hq.1])
  have hb : uCurve ((1 - ε) * c) Λ v < 0 := by
    rw [Riid288.uCurve_eq hce hΛ]
    exact neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos (Riid288.curveK_pos _ hΛ) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _))
  have hab := (o2Mj_curveOrder hce hΛ ha.2 hv).mp hstart
  let R := characteristicRegion ((1 - ε) * c) Λ a v
  have haG : a ∈ Ico (-Ug) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans ha.1, ha.2⟩
  have hgeo (p : ℝ × ℝ) (hp : p ∈ R) :=
    hgeometry a haG ε hε p ⟨hp.1, hp.2.1.trans_lt hb, hp.2.2.1, hp.2.2.2.trans hterminal⟩
  have hprod (p : ℝ × ℝ) (hp : p ∈ R) :
      |Model2.renormLapse De Ω2e re p * (re p - |p.1| / 2) -
        Model2.renormLapse D Ω2 r p * (r p - |p.1| / 2)| ≤
        P * ε * |p.1| ^ (c ^ 2 - θ) := by
    obtain ⟨hd, hde, hprofile, hγ, hB3, hB4⟩ := hpoint p hp
    have hg := hgeo p hp
    have hs : p.1 ∈ Ico (-Ur) 0 :=
      ⟨(neg_le_neg (min_le_left _ _)).trans (ha.1.trans hp.1), hp.2.1.trans_lt hb⟩
    have hseg (t : ℝ) (ht : t ∈ Icc (vCurve ((1 - ε) * c) Λ p.1) p.2) :
        (p.1, t) ∈ R := ⟨hp.1, hp.2.1, ht.1, ht.2.trans hp.2.2.2⟩
    have hr := hradius ε hε p.1 hs p.2 hg.1.2 hp.2.2.1
      (hp.2.2.2.trans hterminal) D De Ω2 r φ Ω2e re φe hSol hSole
      (fun t ht => ⟨hsub (hseg t ht), hsube (hseg t ht)⟩) (by
        intro t ht
        obtain ⟨hdr, hdre, hpr, _, _, hm⟩ := hpoint (p.1, t) (hseg t ht)
        exact ⟨hdr, hdre, hpr, hm⟩)
      (hdata p.1 ⟨hp.1, hp.2.1⟩).1 (hdata p.1 ⟨hp.1, hp.2.1⟩).2
    have hx : 0 < |p.1| := abs_pos.mpr hs.2.ne
    have hy : 0 < |p.2| := abs_pos.mpr hg.2.1.ne
    have hell0 : 0 ≤ 1 + Real.log (1 / |p.1|) := by
      have hh := Real.log_nonneg ((le_div_iff₀ hx).mpr (by simpa using hg.2.2.2))
      linarith only [hh]
    have hcap : ε * (1 + Real.log (1 / |p.1|)) ≤ H := by
      have hell : Real.log (1 / |p.1|) ≤ Real.log (1 / |p.2|) :=
        Real.log_le_log (one_div_pos.mpr hx) (one_div_le_one_div_of_le hy hg.2.2.1)
      exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hell) hε0).trans
        (o2C2w_stripLogCap n hn c Λ ε p.2 hΛ hc hε.1 hε.2 hg.2.1
          (hp.2.2.2.trans hterminal))
    have hδ : |re p - r p| ≤ Dp * ε * |p.1| ^ (c ^ 2 + 2 - θ) := by
      have hlog := o2C2w_logLoss |p.1| θ hx hθ (by linarith)
      have hh := hr.1.trans (mul_le_mul_of_nonneg_left hlog
        (show 0 ≤ Cr * ε * |p.1| ^ (c ^ 2 + 2) by positivity))
      calc
        _ ≤ _ := hh
        _ = Dp * ε * |p.1| ^ (c ^ 2 + 2 - θ) := by
          dsimp [Dp]
          rw [Real.rpow_sub hx]
          rw [Real.rpow_neg hx.le]
          ring
    have hγpos : 0 < Model2.renormLapse D Ω2 r p := div_pos (hSol.2.2.2.2.2.1 p (hsub hp)) hd
    have hγepos : 0 < Model2.renormLapse De Ω2e re p := div_pos (hSole.2.2.2.2.2.1 p (hsube hp)) hde
    have hγb : Model2.renormLapse D Ω2 r p ≤ Bp * |p.1| ^ (-(2 : ℝ)) :=
      hγ.trans (by dsimp [Bp]; gcongr; linarith)
    have hradb : |r p - |p.1| / 2| ≤ Bp * |p.1| ^ (c ^ 2 + 2) :=
      hr.2.trans (by dsimp [Bp]; gcongr; linarith)
    exact o2Mj_radiusProduct |p.1| (c ^ 2) θ ε A Bp Dp H _ _ _ _ hx hg.2.2.2
      hθ (by linarith) hε0 hA hBp hDp hH hγpos hγepos hB3 hcap hγb hradb hδ
  have hpointJ (s : ℝ) (hs : s ∈ Icc a (uCurve ((1 - ε) * c) Λ v)) :
      |printedJ1 De Ω2e re ((1 - ε) * c) Λ (s, v) -
        printedJ1 D Ω2 r ((1 - ε) * c) Λ (s, v)| ≤
        |Λ| * P * ε * |s| ^ (c ^ 2 - θ) := by
    have hcv := (o2Mj_curveOrder hce hΛ (hs.2.trans_lt hb) hv).mpr hs.2
    have hcur := hprod (s, v) ⟨hs.1, hs.2, hcv, le_rfl⟩
    have hbd := hprod (s, vCurve ((1 - ε) * c) Λ s) ⟨hs.1, hs.2, le_rfl, hcv⟩
    let f := fun p => Model2.renormLapse De Ω2e re p * (re p - |p.1| / 2) -
      Model2.renormLapse D Ω2 r p * (r p - |p.1| / 2)
    have heq : printedJ1 De Ω2e re ((1 - ε) * c) Λ (s, v) -
        printedJ1 D Ω2 r ((1 - ε) * c) Λ (s, v) =
        |Λ| / 2 * (f (s, v) - f (s, vCurve ((1 - ε) * c) Λ s)) := by
      dsimp [printedJ1, f]; ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ |Λ| / 2)]
    have hh := mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hcur hbd))
      (show 0 ≤ |Λ| / 2 by positivity)
    convert hh using 1 <;> ring
  have hcont := (o2Mj_printedJ1_continuous hSole hce hΛ hv hsube
    (fun p hp => (hpoint p hp).2.1.ne')).sub
      (o2Mj_printedJ1_continuous hSol hce hΛ hv hsub
        (fun p hp => (hpoint p hp).1.ne'))
  have hh := o2J2_integralBound hab hb hgain (show 0 ≤ |Λ| * P by positivity) hε0
    (hcont.intervalIntegrable_of_Icc hab) (fun s hs => by
      convert hpointJ s hs using 1 <;> congr 1 <;> ring)
  have hcoeff : |Λ| * P / (1 + c ^ 2 - θ) ≤ C := by dsimp [C]; linarith
  have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hε0)
    (Real.rpow_nonneg (abs_nonneg a) (1 + c ^ 2 - θ))
  exact hh.trans (by convert hh' using 1 <;> ring)

end CriticalCollapse.O2Chain

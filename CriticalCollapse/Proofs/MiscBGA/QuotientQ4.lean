module

public import CriticalCollapse.Proofs.MiscBGA.QuotientEnergy
public import CriticalCollapse.Proofs.MiscBGA.QuotientTransport

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set Filter Topology MeasureTheory

/-- Analytic Q4 assembly for Graph node GT-CONT-N52: the sum of both source energy terms, divided by V^2 and the
positive u weight, extends jointly continuously and is zero at V=0,
including the corner. The double integral keeps the exact |u'| inverse
weight and the leading V established in the change of variables. -/
theorem gtContN52_jointQ4 {g q : ℝ × ℝ → ℝ} {w : ℝ → ℝ} {a b V0 : ℝ}
    (hab : a ≤ b) (hb : b < 0)
    (hw : ContinuousOn w (Icc a b)) (hwp : ∀ u ∈ Icc a b, 0 < w u)
    (hq : Continuous q)
    (hrel : ∀ p ∈ Icc a b ×ˢ Icc 0 V0, g p=p.2*q p) :
    ∃ Q : ℝ × ℝ → ℝ, Continuous Q ∧
      (∀ p ∈ Icc a b ×ˢ Icc 0 V0, 0 < p.2 →
        Q p=((∫ t in (0:ℝ)..p.2, (g (p.1,t))^2)+
          (∫ s in p.1..b, ∫ t in (0:ℝ)..p.2, |s|⁻¹*(g (s,t))^2))/(p.2^2*w p.1)) ∧
      (∀ u ∈ Icc a b, Q (u,0)=0) := by
  obtain ⟨E,hE,hEeq,hE0⟩ := gtContN52_jointEnergy hq hrel
  obtain ⟨H,hH,hHeq,hH0⟩ := gtContN52_jointIntegratedEnergy hab hb hE hE0
  let clip := fun u : ℝ => min b (max a u)
  have hclip : ∀ u, clip u ∈ Icc a b := fun u =>
    ⟨le_min hab (le_max_left _ _),min_le_left _ _⟩
  have hfix : ∀ u ∈ Icc a b, clip u=u := by
    intro u hu
    dsimp only [clip]
    rw [max_eq_right hu.1,min_eq_right hu.2]
  let wExt := w ∘ clip
  have hwExt : Continuous wExt := hw.comp_continuous (by dsimp [clip]; fun_prop) hclip
  have hwExtpos : ∀ u, 0 < wExt u := fun u => hwp _ (hclip u)
  let Q := fun p : ℝ × ℝ => (E p+H p)/wExt p.1
  have hQ : Continuous Q := (hE.add hH).div (hwExt.comp continuous_fst)
    (fun p => (hwExtpos p.1).ne')
  refine ⟨Q,hQ,?_,?_⟩
  · intro p hp hV
    have hdouble : H p=
        (∫ s in p.1..b, ∫ t in (0:ℝ)..p.2, |s|⁻¹*(g (s,t))^2)/p.2^2 := by
      rw [hHeq p hp,← intervalIntegral.integral_div]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hp.1.2] at hs
      dsimp only
      rw [hEeq (s,p.2) ⟨⟨hp.1.1.trans hs.1,hs.2⟩,hp.2⟩ hV,
        intervalIntegral.integral_const_mul]
      ring
    have hwEq : wExt p.1=w p.1 := by change w (clip p.1)=_; rw [hfix p.1 hp.1]
    dsimp only [Q]
    rw [hEeq p hp hV,hdouble,hwEq]
    field_simp
  · intro u hu
    dsimp only [Q]
    rw [hE0,hH0,add_zero,zero_div]

/-- Top-order transport and Q4 step for Graph node GT-CONT-N52
. This combines the commuted equation with both
normalized energies and their zero boundary values. No O(V) estimate or V
derivative of the top field is a premise. The source residual and mixed
derivatives still have to be supplied by the seven complete predecessors. -/
theorem gtContN52_topQ4
    {r rU g gU F FV : ℝ × ℝ → ℝ} {w : ℝ → ℝ} {a b V0 : ℝ}
    (hab : a < b) (hb : b < 0) (hV0 : 0 < V0)
    (hw : ContinuousOn w (Icc a b)) (hwp : ∀ u ∈ Icc a b, 0 < w u)
    (hr : ContinuousOn r (Icc a b ×ˢ Icc 0 V0))
    (hrpos : ∀ p ∈ Icc a b ×ˢ Icc 0 V0, 0 < r p)
    (hFV : ContinuousOn FV (Icc a b ×ˢ Icc 0 V0))
    (hF0 : ∀ u ∈ Icc a b, F (u,0)=0)
    (hFd : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 V0,
      HasDerivWithinAt (fun W => F (u,W)) (FV (u,V)) (Icc 0 V0) V)
    (hru : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 V0,
      HasDerivWithinAt (fun s => r (s,V)) (rU (u,V)) (Icc a b) u)
    (hgu : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 V0,
      HasDerivWithinAt (fun s => g (s,V)) (gU (u,V)) (Icc a b) u)
    (heq : ∀ p ∈ Icc a b ×ˢ Icc 0 V0, 2*gU p+rU p/r p*g p=F p)
    (hgb : ∀ V ∈ Icc 0 V0, g (b,V)=0) :
    ∃ Q : ℝ × ℝ → ℝ, Continuous Q ∧
      (∀ p ∈ Icc a b ×ˢ Icc 0 V0, 0 < p.2 →
        Q p=((∫ t in (0:ℝ)..p.2, (g (p.1,t))^2)+
          (∫ s in p.1..b, ∫ t in (0:ℝ)..p.2, |s|⁻¹*(g (s,t))^2))/(p.2^2*w p.1)) ∧
      (∀ u ∈ Icc a b, Q (u,0)=0) := by
  obtain ⟨q,hq,hrel⟩ := gtContN52_topTransportQuotient hab hV0 hr hrpos hFV hF0 hFd hru hgu heq hgb
  exact gtContN52_jointQ4 hab.le hb hw hwp hq hrel

end CriticalCollapse.MiscBGA

module

public import CriticalCollapse.Proofs.ExtOwnerD.TopEnergy
public import CriticalCollapse.Proofs.ExtOwnerD.NormalTransport

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set Filter Topology MeasureTheory

/-- Graph node P52P-N, top-Q4 step:
both exact normalized energy terms extend jointly continuously and vanish
on V=0 from a continuous O(V) field. The outgoing data may be nonzero. -/
theorem p52pN_topQ4_of_linear_bound {a b T C : ℝ} {g : ℝ × ℝ → ℝ}
    {w : ℝ → ℝ} (hab : a ≤ b) (hb : b < 0) (hT : 0 < T) (hC : 0 ≤ C)
    (hw : ContinuousOn w (Icc a b)) (hwp : ∀ u ∈ Icc a b, 0 < w u)
    (hg : ContinuousOn g (Icc a b ×ˢ Icc 0 T))
    (hbound : ∀ p ∈ Icc a b ×ˢ Icc 0 T, |g p| ≤ C*p.2) :
    ∃ Q : ℝ × ℝ → ℝ, Continuous Q ∧
      (∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < p.2 →
        Q p=((∫ t in (0:ℝ)..p.2, (g (p.1,t))^2)+
          (∫ s in p.1..b, ∫ t in (0:ℝ)..p.2, |s|⁻¹*(g (s,t))^2))/(p.2^2*w p.1)) ∧
      (∀ u ∈ Icc a b, Q (u,0)=0) := by
  obtain ⟨E,hE,hEeq,hE0,_⟩ := p52pN_topEnergy_continuous hab hT hC hg hbound
  obtain ⟨H,hH,hHeq,hH0⟩ := MiscBGA.gtContN52_jointIntegratedEnergy hab hb hE hE0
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
      rw [hEeq (s,p.2) ⟨⟨hp.1.1.trans hs.1,hs.2⟩,hp.2⟩,
        intervalIntegral.integral_const_mul]
      ring
    have hwEq : wExt p.1=w p.1 := by change w (clip p.1)=_; rw [hfix p.1 hp.1]
    dsimp only [Q]
    rw [hEeq p hp,hdouble,hwEq]
    field_simp
  · intro u hu
    dsimp only [Q]
    rw [hE0,hH0,add_zero,zero_div]

/-- Graph node P52P-N, analytic top transport and energy step
: positive radius and a C1 vanishing residual
on a compact characteristic rectangle propagate merely O(V) outgoing
data, and give the continuous top Q4 with its zero boundary trace.
The actual renormalized residual still has to be extracted from F1/F2. -/
theorem p52pN_topQ4_of_transport {a b T L : ℝ}
    {r rU g gU F FV : ℝ × ℝ → ℝ} {w : ℝ → ℝ}
    (hab : a < b) (hb : b < 0) (hT : 0 < T) (hL : 0 ≤ L)
    (hw : ContinuousOn w (Icc a b)) (hwp : ∀ u ∈ Icc a b, 0 < w u)
    (hr : ContinuousOn r (Icc a b ×ˢ Icc 0 T))
    (hrpos : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < r p)
    (hg : ContinuousOn g (Icc a b ×ˢ Icc 0 T))
    (hFV : ContinuousOn FV (Icc a b ×ˢ Icc 0 T))
    (hF0 : ∀ u ∈ Icc a b, F (u,0)=0)
    (hFd : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      HasDerivWithinAt (fun W => F (u,W)) (FV (u,V)) (Icc 0 T) V)
    (hru : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      HasDerivWithinAt (fun s => r (s,V)) (rU (u,V)) (Icc a b) u)
    (hgu : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      HasDerivWithinAt (fun s => g (s,V)) (gU (u,V)) (Icc a b) u)
    (heq : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 2*gU p+rU p/r p*g p=F p)
    (hedge : ∀ V ∈ Icc 0 T, |g (b,V)| ≤ L*V) :
    (∃ C : ℝ, 0 < C ∧ ∀ p ∈ Icc a b ×ˢ Icc 0 T, |g p| ≤ C*p.2) ∧
    ∃ Q : ℝ × ℝ → ℝ, Continuous Q ∧
      (∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < p.2 →
        Q p=((∫ t in (0:ℝ)..p.2, (g (p.1,t))^2)+
          (∫ s in p.1..b, ∫ t in (0:ℝ)..p.2, |s|⁻¹*(g (s,t))^2))/(p.2^2*w p.1)) ∧
      (∀ u ∈ Icc a b, Q (u,0)=0) := by
  let K := Icc a b ×ˢ Icc 0 T
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hne : K.Nonempty := ⟨(a,0),⟨⟨le_rfl,hab.le⟩,⟨le_rfl,hT.le⟩⟩⟩
  obtain ⟨p₀,hp₀,hmin⟩ := hK.exists_isMinOn hne hr
  obtain ⟨p₁,hp₁,hmax⟩ := hK.exists_isMaxOn hne hr
  obtain ⟨p₂,hp₂,hFM⟩ := hK.exists_isMaxOn hne hFV.abs
  let M := |FV p₂|
  have hM : 0 ≤ M := abs_nonneg _
  have hFb : ∀ p ∈ K, |F p| ≤ M*p.2 := by
    intro p hp
    have hder : ∀ t ∈ Icc 0 p.2,
        HasDerivWithinAt (fun V => F (p.1,V)) (FV (p.1,t)) (Icc 0 p.2) t := by
      intro t ht
      exact (hFd p.1 hp.1 t ⟨ht.1,ht.2.trans hp.2.2⟩).mono (Icc_subset_Icc le_rfl hp.2.2)
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder
      (fun t ht => by rw [Real.norm_eq_abs]; exact hFM ⟨hp.1,⟨ht.1,ht.2.trans hp.2.2⟩⟩)
      (convex_Icc 0 p.2) (show (0:ℝ) ∈ Icc 0 p.2 from ⟨le_rfl,hp.2.1⟩)
      (show p.2 ∈ Icc 0 p.2 from ⟨hp.2.1,le_rfl⟩)
    simpa only [Real.norm_eq_abs,hF0 p.1 hp.1,sub_zero,abs_of_nonneg hp.2.1] using hh
  let C₀ := (Real.sqrt (r p₁)/Real.sqrt (r p₀))*(L+(b-a)*M/2)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hgb : ∀ p ∈ K, |g p| ≤ (C₀+1)*p.2 := by
    have hh := p52pN_topTransport_bound hab.le (hrpos p₀ hp₀) hM hL
      (fun p hp => ⟨hmin hp,hmax hp⟩) hru hgu heq hFb hedge
    intro p hp
    exact (hh p hp).trans (by dsimp only [C₀]; nlinarith [hp.2.1])
  exact ⟨⟨C₀+1,by linarith,hgb⟩,
    p52pN_topQ4_of_linear_bound hab.le hb hT (by linarith : 0 ≤ C₀+1) hw hwp hg hgb⟩

end CriticalCollapse.ExtOwnerD

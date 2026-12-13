module

public import CriticalCollapse.Proofs.MgEndB.SourceSliceActual
public import CriticalCollapse.Proofs.MgEndB.PsiEnergies

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Filter Topology MeasureTheory Mg155 Cont180 Mgd230 Mgv242 Mgp282 Mgh1290 Mgh1o297 Mgh2292

/-- MG-PSI-SOURCE#sharp, H4MG-CLOSE L203–215: the actual cutoff
consumer bound, at the supplied full-slice constants, with the exact
six-term source constant and additive lower-order term. Lp is the actual
Bondi-time length, fixed before the time or radial cutoff is chosen. -/
theorem psi_source_cutoff {k : ℕ} {Λ R a ρ₀ A At E S : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (ha : 0 < a) (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (ha2 : a ≤ 2*ρ₀) (hA : 0 ≤ A) (hAt : 0 ≤ At) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hpt1 : ∀ t ∈ Ico 0 a, ∀ y ∈ Ioc 0 (r (t,a)), |y*bondiX D r φ a (uB D r t,y)| ≤ A)
    (hptw : ∀ t ∈ Ico 0 a, ∀ y ∈ Ioc 0 (r (t,a)),
      |bondiX D r φ a (uB D r t,y)| ≤ (A+At)*y^(-1+(1/100:ℝ)/2))
    (hens : ∀ t ∈ Ico 0 a,
      (∫ y in (0:ℝ)..r (t,a), y*partialV (bondiImage D r a) (bondiW D r φ a) (uB D r t,y)^2) ≤ E^2 ∧
      (∫ y in (0:ℝ)..r (t,a),
        (bondiW D r φ a (uB D r t,y)-bondiGamBar D r a (uB D r t,y)*bondiX D r φ a (uB D r t,y))^2/y) ≤ E^2 ∧
      (∫ y in (0:ℝ)..r (t,a), y*partialV (bondiImage D r a) (bondiX D r φ a) (uB D r t,y)^2) ≤ S) :
    let ρ : ℝ := 1/100
    let δ := 1-Elem.dataMass Λ R d ρ₀
    let c4 := |Λ| * (4*(A+At)/(δ*Real.sqrt ρ))*E/2
    let U := bondiImage D r a
    let X := bondiX D r φ a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let G := sourceG U gb X
    let T := Function.invFunOn (uB D r) (Icc 0 a)
    let Lp := uB D r a
    let CG := psiSourceConstant Λ δ ρ A At E S Lp R + 240*c4^2*R^5*Lp*E^2
    ∀ u ∈ Ico 0 a, ∀ ε ∈ Ioc 0 (r (u,a)),
      (∫ s in (0:ℝ)..uB D r u, ∫ y in ε..r (T s,a), y^(1-ρ)*G (s,y)^2) ≤
        CG + 60*c4^2*R^(5+ρ)*(∫ s in (0:ℝ)..uB D r u, psiSlice D r φ a ρ ε (T s)) := by
  intro ρ δ c4 U X w gb G T Lp CG u hu ε hε
  let ps := psi U w
  let gp := partialV U ps
  let su := uB D r u
  let B := fun s => r (T s,a)
  let C0 := psiSourceConstant Λ δ ρ A At E S 1 R
  have hR : 0 ≤ R := hd.1.le
  have hC0 : 0 ≤ C0 := psiSourceConstant_nonneg hS (by norm_num) hR
  have hmono := uB_strictMono hd hDp hΛ ha.le
  have hz : uB D r 0 = 0 := by simp [uB]
  have hLp : 0 ≤ Lp := by
    have hh := hmono.monotoneOn ⟨le_rfl,ha.le⟩ ⟨ha.le,le_rfl⟩ ha.le
    simpa only [hz] using hh
  have hsu : 0 ≤ su := by
    have hh := hmono.monotoneOn ⟨le_rfl,ha.le⟩ ⟨hu.1,hu.2.le⟩ hu.1
    simpa only [hz] using hh
  have hsuLp : su ≤ Lp := hmono.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨ha.le,le_rfl⟩ hu.2.le
  have hlin : psiSourceConstant Λ δ ρ A At E S Lp R = Lp*C0 := by
    dsimp only [C0,psiSourceConstant]; ring
  rcases eq_or_lt_of_le hu.1 with hu0 | hup
  · have hsu0 : su = 0 := by dsimp only [su]; rw [← hu0,hz]
    change (∫ s in (0:ℝ)..su, ∫ y in ε..B s, y^(1-ρ)*G (s,y)^2) ≤
      CG + 60*c4^2*R^(5+ρ)*(∫ s in (0:ℝ)..su, psiSlice D r φ a ρ ε (T s))
    rw [hsu0,intervalIntegral.integral_same,intervalIntegral.integral_same,mul_zero,add_zero]
    dsimp only [CG]
    rw [hlin]
    positivity
  have htime : ∀ s ∈ Icc 0 su, T s ∈ Ico 0 a ∧ uB D r (T s) = s := by
    intro s hs
    obtain ⟨t,ht,he⟩ := uB_exists_time hd hΛ hDp hv ⟨le_rfl,ha⟩ hu.1 hu.2 (by simpa only [hz] using hs)
    have hinv : T s = t := by
      dsimp only [T]
      rw [← he]
      exact hmono.injOn.leftInvOn_invFunOn ⟨ht.1,ht.2.trans hu.2.le⟩
    rw [hinv]
    exact ⟨⟨ht.1,ht.2.trans_lt hu.2⟩,he⟩
  have hrad : ∀ s ∈ Icc 0 su, ε ≤ B s ∧ B s ≤ R := by
    intro s hs
    obtain ⟨t,ht,he⟩ := uB_exists_time hd hΛ hDp hv ⟨le_rfl,ha⟩ hu.1 hu.2 (by simpa only [hz] using hs)
    have hinv : T s = t := by
      dsimp only [T]
      rw [← he]
      exact hmono.injOn.leftInvOn_invFunOn ⟨ht.1,ht.2.trans hu.2.le⟩
    change ε ≤ r (T s,a) ∧ r (T s,a) ≤ R
    rw [hinv]
    constructor
    · exact hε.2.trans (radius_decreasing hd hΛ hDp hv ⟨ht.1,ht.2.trans_lt hu.2⟩
        hρ₀ hm ha2 (t := u) ⟨ht.2,hu.2⟩ hu.2.le le_rfl)
    · have hp : (t,a) ∈ deltaP a := mem_deltaP_iff.mpr ⟨ht.1,ht.2.trans hu.2.le,le_rfl,ht.2.trans_lt hu.2⟩
      have hh := (BpMon4.gt08_radiusFlatBound hd hΛ (hDp hp)).2
      linarith only [hh,ha2,hρ₀.2,ht.1]
  let K := cutoffBondi D r a u ε
  have hpow (p:ℝ) : ContinuousOn (fun q:ℝ×ℝ => q.2^p) K :=
    continuousOn_snd.rpow_const (fun q hq => Or.inl (hε.1.trans_le hq.choose_spec.2.2.1).ne')
  obtain ⟨_,_,_,_,hwr,hps,hgp,hG,_,_,_,_⟩ :=
    cutoff_fields_continuousOn (σ := ρ) hΛ hd hDp hv hf hu.1 hu.2 hε.1
  have hiG := (cutoff_slice_intervalIntegrable hΛ hd hρ₀ hm hDp hv ha2 hup hu.2 hε
    ((hpow (1-ρ)).mul (hG.pow 2))).2
  have hi5 := (cutoff_slice_intervalIntegrable hΛ hd hρ₀ hm hDp hv ha2 hup hu.2 hε
    ((continuousOn_snd.pow 5).mul (hgp.pow 2))).2
  have hi3 := (cutoff_slice_intervalIntegrable hΛ hd hρ₀ hm hDp hv ha2 hup hu.2 hε
    ((continuousOn_snd.pow 3).mul (hps.pow 2))).2
  have hiσ := (cutoff_slice_intervalIntegrable hΛ hd hρ₀ hm hDp hv ha2 hup hu.2 hε
    ((hpow (-ρ)).mul (hgp.pow 2))).2
  have hslice : ∀ s ∈ Icc 0 su,
      (∫ y in ε..B s, y^(1-ρ)*G (s,y)^2) ≤ C0 +
        60*c4^2*(∫ y in ε..B s, y^5*gp (s,y)^2) +
        240*c4^2*(∫ y in ε..B s, y^3*ps (s,y)^2) := by
    intro s hs
    have ht := (htime s hs).1
    have hh := psi_source_slice hΛ hd hf hρ₀ hm hDp hv ha2 ht hA hAt hE
      hε.1 (hrad s hs).1 le_rfl (hrad s hs).2 (hpt1 _ ht) (hptw _ ht)
      (hens _ ht).1 (hens _ ht).2.1 (hens _ ht).2.2
    rw [(htime s hs).2] at hh
    exact hh
  have hint := intervalIntegral.integral_mono_on hsu hiG
    (((intervalIntegrable_const : IntervalIntegrable (fun _:ℝ => C0) volume 0 su).add
      (hi5.const_mul (60*c4^2))).add (hi3.const_mul (240*c4^2))) hslice
  rw [intervalIntegral.integral_add
      ((intervalIntegrable_const : IntervalIntegrable (fun _:ℝ => C0) volume 0 su).add (hi5.const_mul (60*c4^2)))
      (hi3.const_mul (240*c4^2)),
    intervalIntegral.integral_add intervalIntegrable_const (hi5.const_mul (60*c4^2)),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hint
  simp only [sub_zero,smul_eq_mul] at hint
  have hgpSlice : ∀ s ∈ Icc 0 su, ContinuousOn (fun y => gp (s,y)) (Icc ε (B s)) := by
    intro s hs
    refine hgp.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ?_)
    refine ⟨T s,⟨(htime s hs).1.1,?_⟩,(htime s hs).2.symm,hy⟩
    by_contra hn
    have hl := hmono ⟨hu.1,hu.2.le⟩ ⟨(htime s hs).1.1,(htime s hs).1.2.le⟩ (not_le.mp hn)
    rw [(htime s hs).2] at hl
    exact hl.not_ge hs.2
  have hsmall5 := psi_source_time_density hsu hε.1 (σ := ρ) (by norm_num [ρ]) hrad hgpSlice hi5 hiσ
  have hwrSlice : ∀ s ∈ Icc 0 su,
      ContinuousOn (fun y => partialV U w (s,y)) (Icc 0 (B s)) := by
    intro s hs
    apply (fullBondi_partials_continuousOn hΛ hd ha hDp hv).2.1.comp
      (continuousOn_const.prodMk continuousOn_id)
    intro y hy
    obtain ⟨v,_,hp,he⟩ := section_mem hΛ hd hDp hv ⟨le_rfl,ha⟩ (htime s hs).1 hy
    rw [(htime s hs).2] at he
    exact ⟨(T s,v),hp,he⟩
  have hsmall3 := psi_source_time_lower_order hsu hε.1.le hrad hwrSlice
    (fun s hs => by have hh := (hens (T s) (htime s hs).1).1; rwa [(htime s hs).2] at hh) hi3
  have hS : (∫ s in (0:ℝ)..su, ∫ y in ε..B s, y^(-ρ)*gp (s,y)^2) =
      ∫ s in (0:ℝ)..su, psiSlice D r φ a ρ ε (T s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hsu] at hs
    dsimp only [psiSlice,gp,ps]
    rw [(htime s hs).2]
  rw [hS] at hsmall5
  have h5 := mul_le_mul_of_nonneg_left hsmall5 (show 0 ≤ 60*c4^2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left hsmall3 (show 0 ≤ 240*c4^2 by positivity)
  have hconst := mul_le_mul_of_nonneg_right hsuLp hC0
  have hlow := mul_le_mul_of_nonneg_left hsuLp (show 0 ≤ 240*c4^2*R^5*E^2 by positivity)
  change (∫ s in (0:ℝ)..su, ∫ y in ε..B s, y^(1-ρ)*G (s,y)^2) ≤
    CG + 60*c4^2*R^(5+ρ)*(∫ s in (0:ℝ)..su, psiSlice D r φ a ρ ε (T s))
  dsimp only [CG]
  rw [hlin]
  dsimp only [su,B,G,gp,ps,U,w,X,gb,T,Function.comp_apply,Pi.mul_apply,Pi.pow_apply] at hint h5 h3 hconst hlow ⊢
  nlinarith only [hint,h5,h3,hconst,hlow]

end CriticalCollapse.MgEndB

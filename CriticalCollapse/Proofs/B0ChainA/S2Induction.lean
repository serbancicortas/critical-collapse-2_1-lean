module

public import CriticalCollapse.Proofs.B0ChainA.S2Transport

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0

/-- Graph node B0-REG41#S2-pure-u-derivatives, inductive source interface. For a=k+2, assume ONLY the smooth
source solution, the positive continuous radius representative supplied by R0,
and the explicit inductive pure/mixed extensions supplied by R0/S1. Then
transport extends u^a phi and u^a log lapse, and Ray u extends u^(a+1) r.
The full Reg41Inputs package and its six Q1-prime assumptions are absent.
The theorem holds for every k and in particular k=0,1 as required. -/
theorem b0Reg41S2_induction_step {n : ℕ} (hn : 1 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hSmooth : ∀ k : ℕ, 2 ≤ k →
      IsDoubleNullSolution k Λ (toUV n '' regionII n Λ uIn) Ω r φ)
    (hR0radius : ∃ rE : ℝ × ℝ → ℝ,
      ContinuousOn rE (reg41Strip n Λ uIn) ∧
      EqOn rE r (reg41Above n Λ uIn) ∧
      ∀ p ∈ reg41Strip n Λ uIn, 0 < rE p)
    (k : ℕ)
    (hs : Reg41UState (toUV n '' regionII n Λ uIn) (reg41Above n Λ uIn)
      (reg41Strip n Λ uIn) k r (fun p => Real.log (Ω p)) φ) :
    Reg41UState (toUV n '' regionII n Λ uIn) (reg41Above n Λ uIn)
      (reg41Strip n Λ uIn) (k+1) r (fun p => Real.log (Ω p)) φ := by
  let R := toUV n '' regionII n Λ uIn
  let A := reg41Above n Λ uIn
  let S := reg41Strip n Λ uIn
  let l := fun p => Real.log (Ω p)
  have hsub : A ⊆ R := fun p hp =>
    (reg41_region_iff hn hΛ).2 ⟨hp.1,hp.2.1,hp.2.2.1.le,hp.2.2.2⟩
  have hd : Reg41LocalDomain R A := by
    refine ⟨hsub,?_,(hSmooth 2 le_rfl).2.1,reg41_subset_closure_interior hn hΛ⟩
    intro p hp
    have ho : {q : ℝ × ℝ | b0VC n Λ q.1 < q.2} ∈ 𝓝 p :=
      (isOpen_lt ((b0VC_continuous n Λ).comp continuous_fst) continuous_snd).mem_nhds hp.2.2.1
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds ho] with q hq hqO
    obtain ⟨h1,h2,_,h4⟩ := (reg41_region_iff hn hΛ).1 hq
    exact ⟨h1,h2,hqO,h4⟩
  have hrs : Reg41LocalSmooth R A r := by
    intro j p hp
    exact ((hSmooth (j+2) (by omega)).2.2.2.1.of_le (by norm_cast; omega)) p (hsub hp)
  have hps : Reg41LocalSmooth R A φ := by
    intro j p hp
    exact ((hSmooth (j+2) (by omega)).2.2.2.2.1.of_le (by norm_cast; omega)) p (hsub hp)
  have hls : Reg41LocalSmooth R A l := by
    intro j p hp
    exact (((hSmooth (j+2) (by omega)).2.2.1.log
      (fun q hq => ((hSmooth 2 le_rfl).2.2.2.2.2.1 q hq).ne')).of_le
        (by norm_cast; omega)) p (hsub hp)
  obtain ⟨rE,hEc,hEq,hEpos⟩ := hR0radius
  have hAS : A ⊆ S := by
    dsimp only [A,S]
    rw [← reg41_above_union_cone hΛ]
    exact subset_union_left
  have hrpos : ∀ p ∈ A, 0 < r p := fun p hp => (hEq hp) ▸ hEpos p (hAS hp)
  have hrn : ∀ p ∈ A, r p ≠ 0 := fun p hp => (hrpos p hp).ne'
  have hri0 : Reg41LocalExt A S (fun p => (r p)⁻¹) :=
    ⟨fun p => (rE p)⁻¹,hEc.inv₀ (fun p hp => (hEpos p hp).ne'),fun p hp => congrArg Inv.inv (hEq hp)⟩
  have hsq0 : Reg41LocalExt A S (fun p => Real.sqrt (r p)) :=
    ⟨fun p => Real.sqrt (rE p),hEc.sqrt,fun p hp => congrArg Real.sqrt (hEq hp)⟩
  have hsi0 : Reg41LocalExt A S (fun p => (Real.sqrt (r p))⁻¹) :=
    ⟨fun p => (Real.sqrt (rE p))⁻¹,hEc.sqrt.inv₀ (fun p hp => (Real.sqrt_pos.2 (hEpos p hp)).ne'),
      fun p hp => by dsimp only; rw [hEq hp]⟩
  obtain ⟨_,hunique,hOm,hRadius,hScalar,hpos,heqs⟩ := hSmooth 2 le_rfl
  have heG : EqOn (partialU R (partialV R φ)) (reg41G R r φ) A := by
    intro p hp
    have he := (heqs p (hsub hp)).1
    have hr0 := hrn p hp
    dsimp [reg41G]
    field_simp
    linarith only [he]
  have heHL : EqOn (partialV R (partialU R l)) (reg41HL R Λ l φ) A := by
    intro p hp
    rw [reg41Local_comm hd hls hp]
    have he := (heqs p (hsub hp)).2.2.1
    simp only [reg41HL,l,Real.exp_log (hpos p (hsub hp))]
    linarith only [he]
  have heHR : EqOn (partialU R (partialV R r)) (reg41HR Λ l r) A := by
    intro p hp
    have he := (heqs p (hsub hp)).2.1
    simp only [reg41HR,l,Real.exp_log (hpos p (hsub hp))]
    linarith only [he]
  have heRU : EqOn (partialU R (partialU R r)) (reg41RU R r l φ) A := by
    intro p hp
    have he := reg41_ray_expanded hunique (hOm.differentiableOn (by norm_num))
      ((Calc.contDiffOn_partialU hunique hRadius).differentiableOn (by norm_num))
      hpos (hsub hp) (1,0) (r p) (partialU R φ p)
      ((heqs p (hsub hp)).2.2.2.1)
    simpa only [reg41RU,pow_two,partialU,R,l] using he
  have hWeighted : EqOn (partialV R (fun p => Real.sqrt (r p)*partialU R φ p))
      (reg41ScalarSource R r φ) A := by
    have hss := reg41LocalSmooth_sqrt hrs hrn
    have hpu := reg41LocalSmooth_partial hd true hps
    intro p hp
    have hh := reg41Local_partial_mul hd false hss hpu hp
    have hh' := reg41Local_partial_sqrt hd false hrs hrn hp
    simp only [reg41Partial_true,reg41Partial_false] at hh hh'
    rw [hh,hh']
    have he := (heqs p (hsub hp)).1
    rw [← reg41Local_comm hd hps hp] at he
    have hsq := Real.sq_sqrt (hrpos p hp).le
    have hsn := (Real.sqrt_pos.2 (hrpos p hp)).ne'
    dsimp [reg41ScalarSource]
    field_simp
    rw [hsq]
    linarith only [he]
  obtain ⟨hp, hl, hr, hpv, hrv⟩ := hs
  have hp0 := hp 0 (by omega)
  have hl0 := hl 0 (by omega)
  have hr0 := hr 0 (by omega)
  have hpu := (reg41AlongGood_succ.1 hp).2
  have hru := (reg41AlongGood_succ.1 hr).2
  have hru0 := hru 0 (by omega)
  simp only [reg41Partial_true] at hpu hru hru0
  have hri := reg41AlongGood_inv hd true k hrs hrn hri0
    (reg41AlongGood_mono (show k ≤ k + 2 by omega) hr)
  have hG := reg41AlongGood_G hd true k hrs hps hrn hri
    (reg41AlongGood_mono (Nat.le_succ k) hru) hrv hpu hpv
  have hpv' : Reg41AlongGood R A S true (k + 1) (partialV R φ) :=
    reg41AlongGood_succ.2 ⟨hpv 0 (by omega), by
      simp only [reg41Partial_true]
      exact reg41AlongGood_congr hd heG.symm hG⟩
  have hHR := reg41AlongGood_HR hd true k Λ hls hrs
    (reg41AlongGood_mono (Nat.le_succ k) hl)
    (reg41AlongGood_mono (show k ≤ k + 2 by omega) hr)
  have hrv' : Reg41AlongGood R A S true (k + 1) (partialV R r) :=
    reg41AlongGood_succ.2 ⟨hrv 0 (by omega), by
      simp only [reg41Partial_true]
      exact reg41AlongGood_congr hd heHR.symm hHR⟩
  have hsqS := reg41LocalSmooth_sqrt hrs hrn
  have hsiS := reg41LocalSmooth_inv hsqS (fun p hp => (Real.sqrt_pos.2 (hrpos p hp)).ne')
  have hsq := reg41AlongGood_sqrt hd true (k + 1) hrs hrpos hsq0 hsi0
    (reg41AlongGood_mono (Nat.le_succ (k + 1)) hr)
  have hsi := reg41AlongGood_inv hd true (k + 1) hsqS
    (fun p hp => (Real.sqrt_pos.2 (hrpos p hp)).ne') hsi0 hsq
  have hpuS := reg41LocalSmooth_partial hd true hps
  simp only [reg41Partial_true] at hpuS
  have hsource := reg41AlongGood_scalarSource hd true (k + 1) hrs hps hrpos hru hpv' hsi
  have hgS := reg41LocalSmooth_mul hsqS hpuS
  have hg := s2_transport (by omega) hΛ hd hgS
    hWeighted (k + 1) hsource
  have hpu' : Reg41AlongGood R A S true (k + 1) (partialU R φ) := by
    apply reg41AlongGood_congr hd (f := fun p => (Real.sqrt (r p))⁻¹ *
      (Real.sqrt (r p) * partialU R φ p)) _ (reg41AlongGood_mul hd true (k + 1) hsiS hgS hsi hg)
    intro p hp
    simp only [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 (hrpos p hp)).ne', one_mul]
  have hp' : Reg41AlongGood R A S true (k + 2) φ :=
    reg41AlongGood_succ.2 ⟨hp0, by simpa only [reg41Partial_true] using hpu'⟩
  have hHL := reg41AlongGood_HL hd true (k + 1) Λ hls hps hl hpu' hpv'
  have hluS := reg41LocalSmooth_partial hd true hls
  simp only [reg41Partial_true] at hluS
  have hlu' := s2_transport (by omega) hΛ hd hluS heHL (k + 1) hHL
  have hl' : Reg41AlongGood R A S true (k + 2) l :=
    reg41AlongGood_succ.2 ⟨hl0, by simpa only [reg41Partial_true] using hlu'⟩
  have hRU := reg41AlongGood_RU hd true (k + 1) hrs hls hps
    (reg41AlongGood_mono (Nat.le_succ (k + 1)) hr) hru hlu' hpu'
  have hruu : Reg41AlongGood R A S true (k + 1) (partialU R (partialU R r)) :=
    reg41AlongGood_congr hd heRU.symm hRU
  have hru' : Reg41AlongGood R A S true (k + 2) (partialU R r) :=
    reg41AlongGood_succ.2 ⟨hru0, by simpa only [reg41Partial_true] using hruu⟩
  have hr' : Reg41AlongGood R A S true (k + 3) r :=
    reg41AlongGood_succ.2 ⟨hr0, by simpa only [reg41Partial_true] using hru'⟩
  exact ⟨hp', hl', hr', hpv', hrv'⟩

end CriticalCollapse.B0ChainA

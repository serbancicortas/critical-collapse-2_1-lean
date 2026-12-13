module

public import CriticalCollapse.Proofs.GtCore148.HigherVolterra
public import CriticalCollapse.Proofs.GtCore148.HigherTransport

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set GtMisc DoubleNull CtxHol

/-- Graph node GT-22#higher-order-induction:
restriction preserves every pure iterate through its available classical order. -/
theorem gt22_pureIterates_subset {D Q : Set (ℝ × ℝ)} (hQD : Q ⊆ D)
    (hQ : UniqueDiffOn ℝ Q) (hD : UniqueDiffOn ℝ D) (n : ℕ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) :
    EqOn ((partialU Q)^[n] f) ((partialU D)^[n] f) Q ∧
    EqOn ((partialV Q)^[n] f) ((partialV D)^[n] f) Q := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | succ n ih =>
    have hn : ContDiffOn ℝ n f D := hf.of_le (by norm_cast; omega)
    have he := ih hn
    have cU : ContDiffOn ℝ 1 ((partialU D)^[n] f) D :=
      GGGou2.contDiffOn_iterate_partialU hD n 1 (by simpa only [Nat.add_comm n 1] using hf)
    have cV : ContDiffOn ℝ 1 ((partialV D)^[n] f) D :=
      Calc.contDiffOn_iterate_partialV hD n 1 (by simpa only [Nat.add_comm n 1] using hf)
    constructor
    · intro p hp
      simp only [Function.iterate_succ_apply']
      rw [partialU_congr he.1 hp]
      exact Model2.partialU_subset hQD hQ hp (cU.differentiableOn one_ne_zero p (hQD hp))
    · intro p hp
      simp only [Function.iterate_succ_apply']
      rw [partialV_congr he.2 hp]
      exact Model2.partialV_subset hQD hQ hp (cV.differentiableOn one_ne_zero p (hQD hp))

/-- Graph node GT-22#higher-order-induction:
the all-order wave transport estimate holds on the original arbitrary past
subset S, with original-D derivatives, including its boundary. The forcing
bound is exposed as an input to this intermediate transport lemma; deriving
the scalar highest-jet linear bound remains part of the owner obligation. -/
theorem gt22_wave_pure_past_of_sourceBound {k n : ℕ}
    {Λ rIn u₁ u₂ v₁ v₂ A B : ℝ} {φd : ℝ → ℝ}
    {D S : Set (ℝ × ℝ)} {Ω r φ f G : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω r φ)
    (H : RectanglePast D S u₁ u₂ v₁ v₂) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂)
    (hn : 1 ≤ n) (hf : ContDiffOn ℝ (n+1 : ℕ) f D)
    (hG : ContDiffOn ℝ n G D)
    (heq : EqOn (partialU D (partialV D f)) G D) (hB : 0 ≤ B)
    (hb : ∀ p ∈ S, |((partialU D)^[n] G) p| ≤ B ∧ |((partialV D)^[n] G) p| ≤ B)
    (hEdge : ∀ p ∈ dataEdges u₁ u₂ v₁ v₂,
      |((partialU D)^[n+1] f) p| ≤ A ∧ |((partialV D)^[n+1] f) p| ≤ A) :
    ∀ p ∈ S,
      |((partialU D)^[n+1] f) p| ≤ A+(v₂-v₁)*B ∧
      |((partialV D)^[n+1] f) p| ≤ A+(u₂-u₁)*B := by
  have hD := hdev.2.2.2.2.2.1.2.1
  have hf2 : ContDiffOn ℝ 2 f D := hf.of_le (by norm_cast; omega)
  intro p hp
  have hpR := (H.subset hp).1
  by_cases heU : p.1=u₁
  · have he := hEdge p (Or.inl ⟨heU,hpR.2⟩)
    exact ⟨he.1.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hv) hB)),
      he.2.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu) hB))⟩
  by_cases heV : p.2=v₁
  · have he := hEdge p (Or.inr ⟨hpR.1,heV⟩)
    exact ⟨he.1.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hv) hB)),
      he.2.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu) hB))⟩
  have huP : u₁ < p.1 := lt_of_le_of_ne hpR.1.1 (Ne.symm heU)
  have hvP : v₁ < p.2 := lt_of_le_of_ne hpR.2.1 (Ne.symm heV)
  let Q := Icc u₁ p.1 ×ˢ Icc v₁ p.2
  have hQS : Q ⊆ S := fun q hq => H.past p hp q
    ⟨⟨hq.1.1,hq.1.2.trans hpR.1.2⟩,⟨hq.2.1,hq.2.2.trans hpR.2.2⟩⟩ hq.1.2 hq.2.2
  have hQD : Q ⊆ D := fun _ hq => (H.subset (hQS hq)).2
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc huP).prod (uniqueDiffOn_Icc hvP)
  have ef := gt22_pureIterates_subset hQD hQ hD (n+1) hf
  have eG := gt22_pureIterates_subset hQD hQ hD n hG
  have eqQ : EqOn (partialU Q (partialV Q f)) G Q := by
    intro q hq
    rw [(gt22_restrictSecond hD hQD hQ hf2 hq).2.2.2.1]
    exact heq (hQD hq)
  have htrans := gt22_wave_pure_bounds huP hvP hn (hf.mono hQD) (hG.mono hQD) eqQ hB
    (fun q hq => by rw [eG.1 hq,eG.2 hq]; exact hb q (hQS hq))
    (fun u hU => by
      rw [ef.1 ⟨hU,le_rfl,hvP.le⟩]
      exact (hEdge (u,v₁) (Or.inr ⟨⟨hU.1,hU.2.trans hpR.1.2⟩,rfl⟩)).1)
    (fun v hV => by
      rw [ef.2 ⟨⟨le_rfl,huP.le⟩,hV⟩]
      exact (hEdge (u₁,v) (Or.inl ⟨rfl,⟨hV.1,hV.2.trans hpR.2.2⟩⟩)).2)
  have hpQ : p ∈ Q := ⟨⟨huP.le,le_rfl⟩,hvP.le,le_rfl⟩
  have he := htrans p hpQ
  rw [ef.1 hpQ,ef.2 hpQ] at he
  exact ⟨he.1.trans (add_le_add (le_refl A)
    (mul_le_mul_of_nonneg_right (sub_le_sub_right hpR.2.2 v₁) hB)),
    he.2.trans (add_le_add (le_refl A)
    (mul_le_mul_of_nonneg_right (sub_le_sub_right hpR.1.2 u₁) hB))⟩

/-- Graph node GT-22#higher-order-induction:
the general pure lapse transport on S follows from a bound on the previous
pure forcing jets. All forcing regularity and the original-D wave identity
are discharged from the actual development, including at the top order. -/
theorem gt22_lapsePure_past_of_sourceBound {k n : ℕ}
    {Λ rIn u₁ u₂ v₁ v₂ A B : ℝ} {φd : ℝ → ℝ}
    {D S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω r φ)
    (H : RectanglePast D S u₁ u₂ v₁ v₂) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂)
    (hn : 1 ≤ n) (hnk : n+1 ≤ k) (hB : 0 ≤ B)
    (hb : ∀ p ∈ S,
      |((partialU D)^[n] (omegaForcing Λ D Ω φ)) p| ≤ B ∧
      |((partialV D)^[n] (omegaForcing Λ D Ω φ)) p| ≤ B)
    (hEdge : ∀ p ∈ dataEdges u₁ u₂ v₁ v₂,
      |((partialU D)^[n+1] (fun q => Real.log (Ω q))) p| ≤ A ∧
      |((partialV D)^[n+1] (fun q => Real.log (Ω q))) p| ≤ A) :
    ∀ p ∈ S,
      |((partialU D)^[n+1] (fun q => Real.log (Ω q))) p| ≤ A+(v₂-v₁)*B ∧
      |((partialV D)^[n+1] (fun q => Real.log (Ω q))) p| ≤ A+(u₂-u₁)*B := by
  have hs := hdev.2.2.2.2.2.1
  have co : ContDiffOn ℝ (n+1 : ℕ) Ω D := hs.2.2.1.of_le (by exact_mod_cast hnk)
  have cp : ContDiffOn ℝ (n+1 : ℕ) φ D := hs.2.2.2.2.1.of_le (by exact_mod_cast hnk)
  have cw := co.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have cU := Calc.contDiffOn_partialU hs.2.1 cp
  have cV := Calc.contDiffOn_partialV hs.2.1 cp
  have cG : ContDiffOn ℝ n (omegaForcing Λ D Ω φ) D :=
    (cU.mul cV).neg.add (contDiffOn_const.mul (co.of_le (by norm_cast; omega)))
  have heq : EqOn (partialU D (partialV D (fun q => Real.log (Ω q))))
      (omegaForcing Λ D Ω φ) D := by
    intro p hp
    unfold omegaForcing
    linear_combination (hs.2.2.2.2.2.2 p hp).2.2.1/2
  exact gt22_wave_pure_past_of_sourceBound hdev H hu hv hn cw cG heq hB hb hEdge

end CriticalCollapse.GtCore148

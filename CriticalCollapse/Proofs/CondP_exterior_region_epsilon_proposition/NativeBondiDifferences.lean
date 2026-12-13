module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.NativeBondi
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.NativeEstimates

@[expose] public section
namespace CriticalCollapse.Cond

open Set B0 DoubleNull Elem Geom P66ExtA

/-- Transfer the six physical Bondi difference families to the native radial
profiles on the full closed outgoing slices. -/
theorem exteriorNative_bondiDifferences
    {n : ℕ} {Λ a t W Y V₀ ε q α η CD C : ℝ}
    (ht : t < 0) (hWpos : 0 < W) (hV : 0 < V₀) (hCD_C : CD ≤ C) (hε : 0 ≤ ε)
    {Ω r φ Ωb rb φb : ℝ × ℝ → ℝ} :
    let Q := exteriorRectangle a t W
    let QSharp := exteriorRectangle a t Y
    let DB := b0P n a V₀
    QSharp ⊆ Q → QSharp ⊆ DB →
    IsDoubleNullSolution 3 Λ Q Ω r φ → IsDoubleNullSolution 3 Λ DB Ωb rb φb →
    (∀ p ∈ Q, 0 < partialV Q r p) → (∀ p ∈ DB, 0 < partialV DB rb p) →
    (∀ p ∈ QSharp,
      let x := |p.1|
      let Γ := lapseGamma Q Ω r
      let Γb := lapseGamma DB Ωb rb
      let G := lapseGammaBar Q r
      let Gb := lapseGammaBar DB rb
      let N := partialU Q φ
      let Nb := partialU DB φb
      |Γ p-Γb p| ≤ CD*ε*x^(-2-2*η) ∧
      |bondiDr1 Q r Γ p-bondiDr1 DB rb Γb p| ≤ CD*ε*x^(-3-2*η) ∧
      |bondiDr2 Q r Γ p-bondiDr2 DB rb Γb p| ≤ CD*ε*x^(-4-2*η) ∧
      |G p-Gb p| ≤ CD*ε*(x^(2-2*η)+p.2*x^(q+1-2*η)) ∧
      |bondiDr1 Q r G p-bondiDr1 DB rb Gb p| ≤ CD*ε*x^(-1-2*η) ∧
      |bondiDr2 Q r G p-bondiDr2 DB rb Gb p| ≤ CD*ε*x^(-2-2*η) ∧
      |bondiDr1 Q r φ p-(1-ε)*bondiDr1 DB rb φb p| ≤ CD*ε*x^(-1-2*η) ∧
      |bondiDr2 Q r φ p-(1-ε)*bondiDr2 DB rb φb p| ≤ CD*ε*x^(-2-2*η) ∧
      |N p-(1-ε)*Nb p| ≤ CD*ε*x^(1-α-2*η) ∧
      |bondiDr1 Q r N p-(1-ε)*bondiDr1 DB rb Nb p| ≤ CD*ε*x^(-2-2*η)) →
    (let Γ := Gt36.bondiGamma Q Ω r
    let Γb := Gt36.bondiGamma DB Ωb rb
    let G := Gt36.bondiGammabar Q r
    let Gb := Gt36.bondiGammabar DB rb
    let N := partialU Q φ
    let Nb := partialU DB φb
    ∀ p ∈ QSharp,
      let x := |p.1|
      (∀ i : ℕ, i ≤ 2 →
        |exteriorBondiRadialAt Q r Γ i p.1 (r p) -
          exteriorBondiRadialAt DB rb Γb i p.1 (rb p)| ≤ C * ε * x^(-2 - (i : ℝ) - 2 * η)) ∧
      |G p - Gb p| ≤ C * ε * (x^(2 - 2 * η) + p.2 * x^(q + 1 - 2 * η)) ∧
      (∀ j ∈ Icc (1 : ℕ) 2,
        |exteriorBondiRadialAt Q r G j p.1 (r p) -
          exteriorBondiRadialAt DB rb Gb j p.1 (rb p)| ≤ C * ε * x^(-(j : ℝ) - 2 * η) ∧
        |exteriorBondiRadialAt Q r φ j p.1 (r p) -
          (1 - ε) * exteriorBondiRadialAt DB rb φb j p.1 (rb p)| ≤
            C * ε * x^(-(j : ℝ) - 2 * η)) ∧
      |N p - (1 - ε) * Nb p| ≤ C * ε * x^(1 - α - 2 * η) ∧
      |exteriorBondiRadialAt Q r N 1 p.1 (r p) -
        (1 - ε) * exteriorBondiRadialAt DB rb Nb 1 p.1 (rb p)| ≤ C * ε * x^(-2 - 2 * η)) := by
  intro Q QSharp DB hQY hSub hSol hDB rpos bpos differences
  intro Γ Γb G Gb N Nb p hp x
  have hpQ := hQY hp
  have hQDiff := hSol.2.1
  have hrQ := hSol.2.2.2.1
  have hφQ := hSol.2.2.2.2.1
  have grow {z w : ℝ} (h : z ≤ CD*ε*w) (hw : 0 ≤ w) := by
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD_C hε) hw)
  have hpB := hSub hp
  have hU0 := hp.1.2.trans_lt ht
  have hSlice : BondiConv2.fixedUSlice Q p.1 = Icc 0 W := by
    ext v
    exact ⟨fun hv => hv.2,fun hv => ⟨hpQ.1,hv⟩⟩
  have hSliceB : BondiConv2.fixedUSlice DB p.1 = Icc (b0VGamma n p.1) V₀ := by
    ext v
    exact ⟨fun hv => hv.2.2,fun hv => ⟨hpB.1,hU0,hv⟩⟩
  have ej {f : ℝ × ℝ → ℝ} {m : ℕ} (hm : m ≤ 3) (hf : ContDiffOn ℝ m f Q)
      (i : ℕ) (hi : i ≤ m) :=
    exteriorNative_radialJets hm hWpos hSlice hQDiff hrQ rpos hf i hi p.2 hpQ.2
  have ejB {f : ℝ × ℝ → ℝ} {m : ℕ} (hm : m ≤ 3) (hf : ContDiffOn ℝ m f DB)
      (i : ℕ) (hi : i ≤ m) :=
    exteriorNative_radialJets hm ((b0Vchart_neg hU0).trans hV) hSliceB hDB.2.1
      hDB.2.2.2.1 bpos hf i hi p.2 hpB.2.2
  have g {D : Set (ℝ × ℝ)} {O R F : ℝ × ℝ → ℝ}
      (h : IsDoubleNullSolution 3 Λ D O R F) (hP : ∀ p ∈ D, 0 < partialV D R p) :
      ContDiffOn ℝ 3 (Gt36.bondiGamma D O R) D :=
    h.2.2.1.div (DoubleNull.contDiffOn_partialV h.2.2.2.1 h.2.1) (fun p hp => (hP p hp).ne')
  have gbar {D : Set (ℝ × ℝ)} {R : ℝ × ℝ → ℝ}
      (h : ContDiffOn ℝ 4 R D) (hD : UniqueDiffOn ℝ D) :
      ContDiffOn ℝ 3 (Gt36.bondiGammabar D R) D :=
    contDiffOn_const.mul (DoubleNull.contDiffOn_partialU h hD)
  have eΓ i (hi : i ≤ 2) := ej (by decide : 3 ≤ 3) (g hSol rpos) i (hi.trans (by decide))
  have eΓb i (hi : i ≤ 2) := ejB (by decide : 3 ≤ 3) (g hDB bpos) i (hi.trans (by decide))
  have eG i (hi : i ≤ 2) := ej (by decide : 3 ≤ 3) (gbar hrQ hQDiff) i (hi.trans (by decide))
  have eGb i (hi : i ≤ 2) := ejB (by decide : 3 ≤ 3) (gbar hDB.2.2.2.1 hDB.2.1) i (hi.trans (by decide))
  have eφ i (hi : i ≤ 2) := ej (by decide : 3 ≤ 3) hφQ i (hi.trans (by decide))
  have eφb i (hi : i ≤ 2) := ejB (by decide : 3 ≤ 3) hDB.2.2.2.2.1 i (hi.trans (by decide))
  have eN := ej (by decide : 2 ≤ 3) (DoubleNull.contDiffOn_partialU hφQ hQDiff) 1 (by decide)
  have eNb := ejB (by decide : 2 ≤ 3) (DoubleNull.contDiffOn_partialU hDB.2.2.2.2.1 hDB.2.1) 1 (by decide)
  have lapse_eq (D : Set (ℝ × ℝ)) (O R : ℝ × ℝ → ℝ) :
      Gt36.bondiGamma D O R = lapseGamma D O R := rfl
  have incoming_eq (D : Set (ℝ × ℝ)) (R : ℝ × ℝ → ℝ) :
      Gt36.bondiGammabar D R = lapseGammaBar D R := rfl
  have radial_eq (D : Set (ℝ × ℝ)) (R F : ℝ × ℝ → ℝ) :
      BdBondi.radial D R F = bondiDr1 D R F := rfl
  obtain ⟨g₀,g₁,g₂,b₀,b₁,b₂,f₁,f₂,n₀,n₁⟩ := differences p hp
  have hw := hp.2.1
  refine ⟨?_,grow b₀ (by positivity),?_,grow n₀ (by positivity),?_⟩
  · intro i hi
    dsimp only [Γ,Γb,x]
    rw [eΓ i hi,eΓb i hi]
    interval_cases i
    · simpa only [Nat.cast_zero,sub_zero,Function.iterate_zero_apply,Prod.mk.eta,
        Gt36.bondiGamma,lapseGamma] using grow g₀ (by positivity)
    · have h : (-2:ℝ) - ((1:ℕ):ℝ) = -3 := by norm_num
      simpa only [h,Function.iterate_one,Prod.mk.eta,lapse_eq,radial_eq] using grow g₁ (by positivity)
    · have h : (-2:ℝ) - ((2:ℕ):ℝ) = -4 := by norm_num
      simpa only [h,Function.iterate_succ_apply',Function.iterate_zero_apply,Prod.mk.eta,
        lapse_eq,radial_eq,bondiDr2] using grow g₂ (by positivity)
  · intro j hj
    dsimp only [G,Gb,x]
    rw [eG j hj.2,eGb j hj.2,eφ j hj.2,eφb j hj.2]
    have hj₁ := hj.1
    have hj₂ := hj.2
    interval_cases j
    · exact ⟨by simpa only [Nat.cast_one,Function.iterate_one,Prod.mk.eta,
          incoming_eq,radial_eq] using grow b₁ (by positivity),
        by simpa only [Nat.cast_one,Function.iterate_one,Prod.mk.eta,
          BdBondi.radial,bondiDr1] using grow f₁ (by positivity)⟩
    · exact ⟨grow b₂ (by positivity),grow f₂ (by positivity)⟩
  · dsimp only [N,Nb,x]
    rw [eN,eNb]
    exact grow n₁ (by positivity)
end CriticalCollapse.Cond

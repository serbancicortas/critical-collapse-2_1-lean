module

public import CriticalCollapse.Proofs.Bt233.Energy
public import CriticalCollapse.Proofs.Bt233.Smallness
public import CriticalCollapse.Proofs.P52gData2.EdgeBounds

@[expose] public section
namespace CriticalCollapse.Bt233
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region#bootstrap-setup
(source L2056–2058): the source outgoing radius-derivative bound gives
the radius increment in P15, by integration of the next within-edge jet. -/
theorem bootstrap_radiusIncrement {k : ℕ} {ε w C T : ℝ}
    {D : Set (ℝ × ℝ)} {ra : ℝ × ℝ → ℝ}
    (hk : 1 ≤ k) (hT : 0 < T) (hD : UniqueDiffOn ℝ D)
    (hleft : ∀ V ∈ Icc 0 T, (-ε,V) ∈ D)
    (hr : ContDiffOn ℝ (k+1 : ℕ) ra D)
    (hbound : ∀ j ≤ k+1, ∀ V ∈ Icc 0 T,
      |((partialV D)^[j] ra) (-ε,V)| ≤ C * ε ^ ((j : ℝ)*w+1))
    {i : ℕ} (hi : i ≤ k-1) {V : ℝ} (hV : V ∈ Icc 0 T) :
    |((partialV D)^[i+1] ra) (-ε,V) - ((partialV D)^[i+1] ra) (-ε,0)| ≤
      C * ε ^ (((i : ℝ)+2)*w+1) * V := by
  have hreg : ContDiffOn ℝ (k+1 : ℕ) (fun t => ra (-ε,t)) (Icc 0 T) :=
    hr.comp (contDiffOn_const.prodMk contDiffOn_id) hleft
  have he (j : ℕ) (hj : j ≤ k+1) := iterate_partialV_trace (uniqueDiffOn_Icc hT)
    hD hleft j (hr.of_le (by exact_mod_cast hj))
  have hdiff := hreg.differentiableOn_iteratedDerivWithin
    (m := i+1) (by exact_mod_cast (show i+1 < k+1 by omega)) (uniqueDiffOn_Icc hT)
  have hdb : ∀ x ∈ Icc 0 T,
      ‖derivWithin (iteratedDerivWithin (i+1) (fun t => ra (-ε,t)) (Icc 0 T))
        (Icc 0 T) x‖ ≤ C * ε ^ (((i : ℝ)+2)*w+1) := by
    intro x hx
    rw [Real.norm_eq_abs,← iteratedDerivWithin_succ]
    have hb := hbound (i+2) (by omega) x hx
    rw [he (i+2) (by omega) x hx] at hb
    simpa only [Nat.add_assoc,Nat.reduceAdd,Nat.cast_add,Nat.cast_ofNat] using hb
  have hm := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_derivWithin_le
    hdiff hdb ⟨le_rfl,hT.le⟩ hV
  rw [he (i+1) (by omega) V hV,he (i+1) (by omega) 0 ⟨le_rfl,hT.le⟩]
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hV.1] using hm

/-- Graph node P:main-proposition-auxiliary-exterior-region#bootstrap-setup
(source L2043–2060): under exactly the listed characteristic vanishing,
jet-matching, lapse Taylor datum, background lapse bounds and outgoing
radius derivative bounds, A1–A4 hold initially with constant one half.
The regularity and data-edge inclusion are those of the auxiliary solution.
The threshold is chosen before u_in, epsilon, V_0, both domains and all
fields; the fixed source estimate constant C_H is made explicit. The
conclusions are direct, in source order, on the two initial edges. -/
theorem mainPropositionAuxiliaryExteriorRegion_bootstrapSetup
    (n k : ℕ) (_hn : 4 ≤ n) (_hk : 2 ≤ k) (C_H : ℝ) (hCH : 1 ≤ C_H)
    (δ₁ δ₂ : ℝ) (_hδ₁ : 1 < δ₁) (hδ₁₂ : δ₁ < δ₂)
    (hδ₂ : δ₂ < Elem.b0c n ^ 2+1) :
    let w := Elem.b0c n ^ 2+1
    ∃ U : ℝ, 0 < U ∧ U ≤ 1 ∧
      ∀ uIn ε : ℝ, 0 < ε → ε < -uIn → -uIn ≤ U →
      ∀ T : ℝ, 0 < T → T ≤ 1 →
      ∀ (Λ : ℝ) (B D : Set (ℝ × ℝ)) (Ω2 r φ Ω2a ra φa : ℝ × ℝ → ℝ),
      IsDoubleNullSolution k Λ D Ω2a ra φa →
      (∀ u ∈ Icc uIn (-ε), (u,0) ∈ D) →
      (∀ V ∈ Icc 0 T, (-ε,V) ∈ D) →
      let ψ := Ren227.renormalizedScalarField k B φ φa
      (∀ V ∈ Icc 0 T, ψ (-ε,V) = 0) →
      (∀ u ∈ Icc uIn (-ε), ∀ j ≤ k, ((partialV D)^[j] ψ) (u,0) = 0) →
      (∀ u ∈ Icc uIn (-ε), ∀ j ≤ k+1,
        ((partialV D)^[j] ra) (u,0) = ((partialV B)^[j] r) (u,0)) →
      (∀ u ∈ Icc uIn (-ε), ∀ j ≤ k,
        ((partialV D)^[j] (fun p => Real.log (Ω2a p))) (u,0) =
          ((partialV B)^[j] (fun p => Real.log (Ω2 p))) (u,0)) →
      (∀ j : ℕ, 1 ≤ j → j ≤ k →
        |((partialV B)^[j] (fun p => Real.log (Ω2 p))) (-ε,0)| ≤
          C_H * ε ^ ((j : ℝ)*w)) →
      (∀ V ∈ Icc 0 T, Real.log (Ω2a (-ε,V)) =
        Ode.taylorPoly k (fun j =>
          ((partialV B)^[j] (fun p => Real.log (Ω2 p))) (-ε,0)) V) →
      (∀ j ≤ k+1, ∀ V ∈ Icc 0 T,
        |((partialV D)^[j] ra) (-ε,V)| ≤ C_H * ε ^ ((j : ℝ)*w+1)) →
      ∀ i ≤ k-1, ∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
        V = 0 ∨ u = -ε →
        |((partialV D)^[i+1] ra) (u,V) - ((partialV B)^[i+1] r) (u,0)| ≤
          (1/2 : ℝ) * V * |u| ^ (((i : ℝ)+1)*w+1+δ₁) ∧
        |((partialV D)^[i] (fun p => Real.log (Ω2a p))) (u,V) -
          ((partialV B)^[i] (fun p => Real.log (Ω2 p))) (u,0)| ≤
          (1/2 : ℝ) * V * |u| ^ ((i : ℝ)*w+δ₂) ∧
        (∫ u' in u..(-ε), |u'| * (partialU D ((partialV D)^[i] ψ) (u',V))^2) ≤
          (1/2 : ℝ) * V^2 * |u| ^ (2*((i : ℝ)+1)*w) ∧
        (∫ V' in 0..V, (((partialV D)^[i+1] ψ) (u,V'))^2) +
          (∫ u' in u..(-ε), ∫ V' in 0..V,
            |u'|⁻¹ * (((partialV D)^[i+1] ψ) (u',V'))^2) ≤
          (1/2 : ℝ) * V^2 * |u| ^ (2*((i : ℝ)+1)*w) := by
  dsimp only
  obtain ⟨U₁,hU₁,hU₁1,habs₁⟩ := bootstrap_increment_absorption
    (hδ₁₂.trans hδ₂) (C := C_H)
  obtain ⟨U₂,hU₂,_,habs₂⟩ := bootstrap_increment_absorption hδ₂ (C := (k+1)*C_H)
  refine ⟨min U₁ U₂,lt_min hU₁ hU₂,(min_le_left _ _).trans hU₁1,?_⟩
  intro uIn ε hε hεin huIn T hT hT1 Λ B D Ω2 r φ Ω2a ra φa hs hbottom hleft
    hψleft hψbottom hrjets hωjets hω hTaylor hrbound i hi u hu V hV hedge
  have hab : uIn < -ε := by linarith
  have hb : -ε ∈ Icc uIn (-ε) := ⟨hab.le,le_rfl⟩
  have hεU := hεin.le.trans huIn
  have hεU₁ := hεU.trans (min_le_left _ _)
  have hεU₂ := hεU.trans (min_le_right _ _)
  have hε1 := hεU₁.trans hU₁1
  have he := bootstrap_energies_zero_of_inputs hab hT hbottom hleft
    hψleft hψbottom hi hu hV hedge
  refine ⟨?_,?_,?_,?_⟩
  · rcases hedge with rfl | rfl
    · rw [hrjets u hu (i+1) (by omega),sub_self]
      simp
    · have hinc := bootstrap_radiusIncrement (by omega : 1 ≤ k) hT hs.2.1 hleft hs.2.2.2.1 hrbound hi hV
      rw [hrjets (-ε) hb (i+1) (by omega)] at hinc
      have h := habs₁ ε hε hεU₁ (((i : ℝ)+1)*(Elem.b0c n^2+1)+1) V _ hV.1
        (by convert hinc using 1; ring)
      simpa only [abs_neg,abs_of_pos hε,add_assoc] using h
  · rcases hedge with rfl | rfl
    · rw [hωjets u hu i (by omega),sub_self]
      simp
    · let c := fun j => ((partialV B)^[j] (fun p => Real.log (Ω2 p))) (-ε,0)
      have hlog : ContDiffOn ℝ k (fun p => Real.log (Ω2a p)) D :=
        hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
      have heq := iterate_partialV_trace (uniqueDiffOn_Icc hT) hs.2.1 hleft i
        (hlog.of_le (by exact_mod_cast (show i ≤ k by omega))) V hV
      rw [iteratedDerivWithin_congr hTaylor hV] at heq
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT)
        (((Ode.contDiff_taylorPoly k c).of_le (by simp)).contDiffAt) hV] at heq
      have hinc := P52gData.iteratedTaylor_increment_bound k c (m := i) hε hε1
        (by positivity : 0 ≤ Elem.b0c n^2+1) (by linarith : 0 ≤ C_H) hω
        ⟨hV.1,hV.2.trans hT1⟩
      rw [P52gData.iteratedTaylor_at_zero k c (show i ≤ k by omega)] at hinc
      rw [heq]
      have h := habs₂ ε hε hεU₂ ((i : ℝ)*(Elem.b0c n^2+1)) V _ hV.1
        (by convert hinc using 1; ring)
      simpa only [abs_neg,abs_of_pos hε] using h
  · rw [he.1]
    positivity
  · rw [he.2]
    positivity

end CriticalCollapse.Bt233

module

public import CriticalCollapse.Proofs.ExtOwnerA.RadiusIncrement
public import CriticalCollapse.Proofs.P5a288.Pointwise
public import CriticalCollapse.Proofs.ExtOwnerB.Edges

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Graph node P52P: integrate the next
normal jet from the bottom edge, using classical within-domain derivatives. -/
theorem normal_increment_of_next_bound {a b T x q C : ℝ} {k j : ℕ}
    {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : D = Icc a b ×ˢ Icc 0 T) (hab : a < b) (hT : 0 < T)
    (hf : ContDiffOn ℝ k f D) (hj : j+1 ≤ k) (u : ℝ) (hu : u ∈ Icc a b)
    (hbound : ∀ v ∈ Icc 0 T, |((partialV D)^[j+1] f) (u,v)| ≤ C*x^q)
    (V : ℝ) (hV : V ∈ Icc 0 T) :
    |((partialV D)^[j] f) (u,V)-((partialV D)^[j] f) (u,0)| ≤ C*V*x^q := by
  subst D
  let D := Icc a b ×ˢ Icc 0 T
  have hUD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
  have hdiff : DifferentiableOn ℝ ((partialV D)^[j] f) D :=
    (Calc.contDiffOn_iterate_partialV hUD j 1 (hf.of_le (by exact_mod_cast (show 1+j ≤ k by omega)))).differentiableOn one_ne_zero
  have hsub : Icc 0 V ⊆ Icc 0 T := Icc_subset_Icc le_rfl hV.2
  have hd : ∀ v ∈ Icc 0 V,
      HasDerivWithinAt (fun v => ((partialV D)^[j] f) (u,v))
        (((partialV D)^[j+1] f) (u,v)) (Icc 0 V) v := by
    intro v hv
    have hh := Calc.hasDerivWithinAt_slice_partialV hu (hdiff (u,v) ⟨hu,hsub hv⟩)
    simpa only [Function.iterate_succ_apply'] using hh.mono hsub
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun v hv => by simpa only [Real.norm_eq_abs] using hbound v (hsub hv))
    (convex_Icc 0 V) (show (0:ℝ) ∈ Icc 0 V from ⟨le_rfl,hV.1⟩)
    (show V ∈ Icc 0 V from ⟨hV.1,le_rfl⟩)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,abs_of_nonneg hV.1] at hh
  nlinarith

/-- Graph node P52P: the radius A1
improvement follows from preliminary radius/lapse weights, the proved
lapse increment and A4 scalar flux. The outgoing scalar is arbitrary.
The top radius increment is obtained from the full commuted Ray-V
identity; no top radius increment is assumed. -/
theorem generalized_radius_from_flux (k : ℕ) (w H R E : ℝ)
    (hk : 2 ≤ k) (hw : 0 ≤ w) (hH : 0 ≤ H) (hR : 0 ≤ R) (hE : 0 ≤ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b T Λ : ℝ) (Ω r φ : ℝ × ℝ → ℝ)
      (c : ℕ → ℝ → ℝ), a < b → b < 0 → |a| ≤ 1 → 0 < T → T ≤ 1 →
    let D := Icc a b ×ˢ Icc 0 T
    let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
    IsDoubleNullSolution k Λ D Ω r φ →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ j ≤ k,
      |((partialV D)^[j] r) (u,V)| ≤ R*|u|^((j:ℝ)*w+1)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
      |((partialV D)^[j] (fun p => Real.log (Ω p))) (u,V)| ≤ R*|u|^((j:ℝ)*w)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i] (fun p => Real.log (Ω p))) (u,V)-
        ((partialV D)^[i] (fun p => Real.log (Ω p))) (u,0)| ≤ E*V*|u|^(((i:ℝ)+1)*w)) →
    (∀ j ≤ k, DifferentiableOn ℝ (c j) (Icc a b)) →
    (∀ u ∈ Icc a b, ∀ j : ℕ, 1 ≤ j → j ≤ k → |c j u| ≤ H*|u|^((j:ℝ)*w)) →
    (∀ u ∈ Icc a b, ∀ j ≤ k, ((partialV D)^[j] φ) (u,0) = c j u) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      (∫ t in 0..V, (((partialV D)^[i+1] ψ) (u,t))^2) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) →
    ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV D)^[i+1] r) (u,V)-((partialV D)^[i+1] r) (u,0)| ≤
        C*V*|u|^(((i:ℝ)+2)*w+1) := by
  let Cl := 2+(k+1)*H
  let B := R+H+Cl+E+1
  have hCl : 0 ≤ Cl := by dsimp [Cl]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hRB : R ≤ B := by dsimp [B]; linarith
  have hEB : E ≤ B := by dsimp [B]; linarith
  have hHB : H ≤ B := by dsimp [B]; linarith
  have hClB : Cl ≤ B := by dsimp [B]; linarith
  have hHClB : H+Cl ≤ B := by dsimp [B]; linarith
  obtain ⟨K,hK,htop⟩ := ExtOwnerA.radius_top_increment_of_lower_differences k B hk hB
  let C := R+K+1
  have hRC : R ≤ C := by dsimp [C]; linarith
  have hKC : K ≤ C := by dsimp [C]; linarith
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro a b T Λ Ω r φ c hab hb ha1 hT hT1
  dsimp only
  intro hs hr hl hli hc hcoef hjets hflux
  let D := Icc a b ×ˢ Icc 0 T
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hx (u : ℝ) (hu : u ∈ Icc a b) : 0 < |u| ∧ |u| ≤ 1 := by
    refine ⟨abs_pos.mpr (hu.2.trans_lt hb).ne,?_⟩
    rw [abs_of_neg (hu.2.trans_lt hb),abs_of_neg (hab.trans hb)] at *
    linarith [hu.1]
  have hlow := P5a288.pointwise_scalarJets_of_flux c hT hT1 hw hH
    (show (0:ℝ) ≤ 1 by norm_num) hs.2.1
    (show D ⊆ Icc a b ×ˢ (univ : Set ℝ) from fun p hp => ⟨hp.1,mem_univ _⟩)
    (Subset.refl D) hs.2.2.2.2.1 hc hcoef hjets
    (by simpa only [one_mul] using hflux)
  have hrinc (u : ℝ) (hu : u ∈ Icc a b) (V : ℝ) (hV : V ∈ Icc 0 T)
      (j : ℕ) (hj : j+1 ≤ k) :
      |((partialV D)^[j] r) (u,V)-((partialV D)^[j] r) (u,0)| ≤
        R*V*|u|^(((j:ℝ)+1)*w+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using normal_increment_of_next_bound rfl hab hT
      (hs.2.2.2.1.of_le (by exact_mod_cast (show k ≤ k+1 by omega))) hj u hu
      (fun v hv => hr u hu v hv (j+1) hj) V hV
  intro u hu V hV i hi
  have hV0 : 0 ≤ V := hV.1
  by_cases hiTop : i+1 = k
  · have hh := htop |u| w T Λ u V D Ω r φ (hx u hu).1 hT hV hs
      (fun v hv => ⟨hu,hv⟩)
      (by
        intro j hj
        refine ⟨(hr u hu V hV j (by omega)).trans (by gcongr),
          (hr u hu 0 h0 j (by omega)).trans (by gcongr),?_⟩
        exact (hrinc u hu V hV j (by omega)).trans (by gcongr))
      (by
        intro j hj hjk
        exact ⟨(hl u hu V hV j hj hjk).trans (by gcongr),
          (hl u hu 0 h0 j hj hjk).trans (by gcongr),
          (hli u hu V hV j hjk).trans (by gcongr)⟩)
      (by
        intro j hj hjk
        have hi' := hlow u hu (hx u hu).1 (hx u hu).2 V hV j (by omega)
        have hi'' : |((partialV D)^[j] φ) (u,V)-c j u| ≤ Cl*V*|u|^(((j:ℝ)+1)*w) := by
          simpa only [Cl,one_add_one_eq_two] using hi'
        have habs := ExtOwnerB.scalar_weight (hx u hu).1 (hx u hu).2
          ⟨hV.1,hV.2.trans hT1⟩ hw hCl (hcoef u hu j hj (by omega)) hi''
        refine ⟨habs.trans (by gcongr),?_,?_⟩
        · rw [hjets u hu j (by omega)]
          exact (hcoef u hu j hj (by omega)).trans (by gcongr)
        · rw [hjets u hu j (by omega)]
          exact hi''.trans (by gcongr))
    rw [hiTop]
    have hic : (i:ℝ)+1 = (k:ℝ) := by exact_mod_cast hiTop
    have he : ((i:ℝ)+2)*w+1 = ((k:ℝ)+1)*w+1 := by nlinarith
    rw [he]
    exact hh.trans (by gcongr)
  · have hj : i+1+1 ≤ k := by omega
    have hh := hrinc u hu V hV (i+1) hj
    simp only [Nat.cast_add,Nat.cast_one] at hh
    have he : ((i:ℝ)+1+1)*w+1 = ((i:ℝ)+2)*w+1 := by ring
    rw [he] at hh
    exact hh.trans (by gcongr)

end CriticalCollapse.ExtOwnerD

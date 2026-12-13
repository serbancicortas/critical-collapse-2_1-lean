module

public import CriticalCollapse.Proofs.ExtOwnerB.RadiusDifferences
public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceSmallness
public import CriticalCollapse.Proofs.ExtOwnerB.DifferencePrimitives
public import CriticalCollapse.Proofs.P51x289.Low
public import CriticalCollapse.Proofs.P51x289.Bootstrap

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph nodes P5IMP-DA1 and
P:main-proposition-exterior-region#difference-improve-a1, analytic step
(P51-P52-IMPROVE L216–226): the actual two Ray equations, A2d/A4d,
the vanishing scalar jets and all four D-PRE clauses give the printed
radius estimates. This lemma takes projections of the auxiliary estimates
as analytic inputs. The solution domain remains fixed while the bound
rectangle may have zero width or height; all derivatives are on the
original domain. This is an analytic lemma, not a node export. -/
theorem difference_radius_on_subrectangles (k : ℕ) (R L P C_D : ℝ)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hP : 0 ≤ P) (hCD : 0 ≤ C_D) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a₀ a ε T t Λ w χ η₁ η₂ η₃ η₄ : ℝ)
      (Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ),
    0 < ε → a₀ < -ε → |a₀| ≤ 1 → 0 < T → T ≤ 1 →
    a ∈ Icc a₀ (-ε) → t ∈ Icc 0 T →
    0 ≤ w → 0 ≤ η₂ → η₂ ≤ η₄ → η₄ ≤ w → η₂ ≤ w+η₁ → η₁ ≤ η₂ →
    let D := Icc a₀ (-ε) ×ˢ Icc 0 T
    let Φ := fun p => φδ p-φε p
    let Δr := fun p => rδ p-rε p
    let ΔΩ := fun p => Ωδ p-Ωε p
    let Δℓ := fun p => Real.log (Ωδ p)-Real.log (Ωε p)
    let F := Cm232.differenceForcing D rδ rε φε
    IsDoubleNullSolution k Λ D Ωδ rδ φδ →
    IsDoubleNullSolution k Λ D Ωε rε φε →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ j ≤ k-1,
      |((partialV D)^[j] rδ) (u,V)| ≤ R*|u|^((j:ℝ)*w+1) ∧
      |((partialV D)^[j] rε) (u,V)| ≤ R*|u|^((j:ℝ)*w+1)) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
      |((partialV D)^[j] (fun p => Real.log (Ωδ p))) (u,V)| ≤ L*|u|^((j:ℝ)*w) ∧
      |((partialV D)^[j] (fun p => Real.log (Ωε p))) (u,V)| ≤ L*|u|^((j:ℝ)*w)) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
      |((partialV D)^[j] φδ) (u,V)| ≤ P*|u|^((j:ℝ)*w) ∧
      |((partialV D)^[j] φε) (u,V)| ≤ P*|u|^((j:ℝ)*w)) →
    (∀ u ∈ Icc a₀ (-ε), ∀ j ≤ k, ((partialV D)^[j] Φ) (u,0) = 0) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV D)^[i+1] Δr) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] Δℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
      P51x289.incomingDifferenceEnergy D Φ a₀ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
      P51x289.outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄)) →
    (hP53GDPRE : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV D)^[i] Δr) (u,V)| ≤ C_D*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] ΔΩ) (u,V)| ≤ C_D*ε^χ*V*|u|^((i:ℝ)*w+(w-1)+η₂) ∧
      |Cm232.mixedV (Icc a₀ (-ε)) D i Δr (u,V)| ≤ C_D*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+η₂) ∧
      |((partialV D)^[i] F) (u,V)| ≤ C_D*ε^χ*V*|u|^(((i:ℝ)+1)*w+η₁-1)) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t,
      |partialV D Δr (u,V)| ≤ K*ε^χ*V^(3/2:ℝ)*|u|^(w+1)*(|u|^η₄+|u|^w)) ∧
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV D)^[i+1] Δr) (u,V)| ≤ K*ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₂)) ∧
    (K*|a₀|^(η₂-η₁) ≤ 1/2 →
      ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV D)^[i+1] Δr) (u,V)| ≤ (1/2:ℝ)*ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁)) := by
  let C := fun m : ℕ => (2:ℝ)^m*(L*C_D+R)+
    (2:ℝ)^m*(R*((2:ℝ)^m*(P+P))+((2:ℝ)^m*P*P)*C_D)
  let K := (∑ m ∈ Finset.range (k+1), C m)+1
  have hC : ∀ m, 0 ≤ C m := by intro m; dsimp [C]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro a₀ a ε T t Λ w χ η₁ η₂ η₃ η₄ Ωδ rδ φδ Ωε rε φε hε ha ha1 hT hT1 haQ htQ
    hw hη₂ hη₂₄ hη₄w hη₁₂ hηorder
  dsimp only
  intro hsδ hsε hr hl hφ hz hboot hpre
  let D := Icc a₀ (-ε) ×ˢ Icc 0 T
  let Φ := fun p => φδ p-φε p
  let Δr := fun p => rδ p-rε p
  have huQ (u : ℝ) (hu : u ∈ Icc a (-ε)) : u ∈ Icc a₀ (-ε) := ⟨haQ.1.trans hu.1,hu.2⟩
  have hVQ (V : ℝ) (hV : V ∈ Icc 0 t) : V ∈ Icc 0 T := ⟨hV.1,hV.2.trans htQ.2⟩
  have hk := hsδ.1
  have hD := hsδ.2.1
  have hΦ : ContDiffOn ℝ k Φ D := hsδ.2.2.2.2.1.sub hsε.2.2.2.2.1
  have hΔr : ContDiffOn ℝ (k+1:ℕ) Δr D := hsδ.2.2.2.1.sub hsε.2.2.2.1
  have hlogδ := hsδ.2.2.1.log (fun p hp => (hsδ.2.2.2.2.2.1 p hp).ne')
  have hlogε := hsε.2.2.1.log (fun p hp => (hsε.2.2.2.2.2.1 p hp).ne')
  have hx (u : ℝ) (hu : u ∈ Icc a (-ε)) : 0 < |u| ∧ |u| ≤ 1 ∧ |u| ≤ |a₀| := by
    have hu0 : u < 0 := by linarith [hu.2]
    have ha0 : a₀ < 0 := by linarith
    refine ⟨abs_pos.mpr hu0.ne,?_,?_⟩ <;>
      rw [abs_of_neg hu0,abs_of_neg ha0] at * <;> linarith [(huQ u hu).1]
  have hlow : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i] Φ) (u,V)| ≤ ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄) := by
    intro u hu V hV i hi
    let f := fun t => ((partialV D)^[i] Φ) (u,t)
    let g := fun t => ((partialV D)^[i+1] Φ) (u,t)
    have hfi : ContDiffOn ℝ 1 ((partialV D)^[i] Φ) D :=
      Calc.contDiffOn_iterate_partialV hD i 1
        (hΦ.of_le (by exact_mod_cast (show 1+i ≤ k by omega)))
    have hgi : ContinuousOn ((partialV D)^[i+1] Φ) D :=
      (Calc.contDiffOn_iterate_partialV hD (i+1) 0
        (hΦ.of_le (by exact_mod_cast (show 0+(i+1) ≤ k by omega)))).continuousOn
    have hmap : MapsTo (fun t => (u,t)) (Icc 0 V) D :=
      fun s hs => ⟨huQ u hu,hs.1,hs.2.trans (hV.2.trans htQ.2)⟩
    have hf : ContinuousOn f (Icc 0 V) := hfi.continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) hmap
    have hg : ContinuousOn g (Icc 0 V) := hgi.comp
      (continuousOn_const.prodMk continuousOn_id) hmap
    have hd : ∀ t ∈ Icc 0 V, HasDerivWithinAt f (g t) (Icc 0 V) t := by
      intro t ht
      have hh := Calc.hasDerivWithinAt_slice_partialV (p := (u,t)) (huQ u hu)
        (hfi.differentiableOn one_ne_zero (u,t) (hmap ht))
      have he : partialV D ((partialV D)^[i] Φ) (u,t) = g t := by
        simp only [g, Function.iterate_succ_apply']
      rw [he] at hh
      exact hh.mono (Icc_subset_Icc le_rfl (hV.2.trans htQ.2))
    have hbulk' : 0 ≤ (∫ s in u..(-ε), ∫ t in 0..V,
        |s|⁻¹ * (((partialV D)^[i+1] Φ) (s,t))^2) := by
      apply intervalIntegral.integral_nonneg hu.2
      intro s hs
      exact intervalIntegral.integral_nonneg hV.1
        (fun t ht => mul_nonneg (inv_nonneg.mpr (abs_nonneg s)) (sq_nonneg _))
    have he : ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄) =
        (ε^χ*|u|^((i:ℝ)*w+η₄))^2*V^2 := by
      rw [show 2*χ = χ*2 by ring, Real.rpow_mul hε.le, Real.rpow_two,
        show 2*(i:ℝ)*w+2*η₄ = ((i:ℝ)*w+η₄)*2 by ring,
        Real.rpow_mul (abs_nonneg u), Real.rpow_two]
      ring
    have henergy : (∫ t in 0..V, (g t)^2) ≤
        (ε^χ*|u|^((i:ℝ)*w+η₄))^2*V^2 := by
      have hh := (hboot u hu V hV i (by omega)).2.2.2
      rw [he] at hh
      exact le_trans (le_add_of_nonneg_right hbulk') hh
    have h := P51x289.primitive_bound_of_square_integral hV.1
      (A := ε^χ*|u|^((i:ℝ)*w+η₄)) (by positivity) hf hg hd
      (hz u (huQ u hu) i (by omega)) henergy
    simpa only [f,mul_assoc,mul_left_comm,mul_comm] using h
  have hvpow (V : ℝ) (hV : V ∈ Icc 0 t) : V^(3/2:ℝ) ≤ V := by
    by_cases hV0 : V=0
    · subst V; norm_num
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
        (lt_of_le_of_ne hV.1 (Ne.symm hV0)) (hV.2.trans (htQ.2.trans hT1)) (by norm_num : (1:ℝ) ≤ 3/2)
  have hsrc (u : ℝ) (hu : u ∈ Icc a (-ε)) (V : ℝ) (hV : V ∈ Icc 0 t)
      (m : ℕ) (hm : m+1 ≤ k-1) :
      |((partialV D)^[m+2] Δr) (u,V)| ≤ K*ε^χ*V*|u|^(((m:ℝ)+2)*w+1+η₂) := by
    have hV0 := hV.1
    have hh := radius_difference_source_bound ordConnected_Icc
      (show (Icc (0:ℝ) T).Nontrivial from ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩)
      hsδ hsε (m := m) (d := η₂) (V := ε^χ*V) (Cᵣ := C_D) (Cₗ := 1) (Cφ := 1) (by omega) ⟨huQ u hu,hVQ V hV⟩ (hx u hu).1
      (mul_nonneg (Real.rpow_nonneg hε.le χ) hV.1) hP (by norm_num : (0:ℝ) ≤ 1)
      (fun j hj => hr u hu V hV j (by omega))
      (fun j hj hjm => hl u hu V hV j hj (by omega))
      (fun j hj hjm => hφ u hu V hV j hj (by omega))
      (fun j hj => by
        have heq := Cm232.normal_sub hD j (hsδ.2.2.2.1.of_le (by norm_cast; omega))
          (hsε.2.2.2.1.of_le (by norm_cast; omega)) (x := (u,V)) ⟨huQ u hu,hVQ V hV⟩
        dsimp only at heq
        rw [← heq]
        have hb := (hpre u hu V hV j (by omega)).1
        have he : ((j:ℝ)+1)*w+1+η₁ = (j:ℝ)*w+1+(w+η₁) := by ring
        rw [he] at hb
        apply hb.trans
        have hv2 : V^2 ≤ V := by nlinarith [hV.1,hV.2.trans (htQ.2.trans hT1)]
        have hxp := Real.rpow_le_rpow_of_exponent_ge (hx u hu).1 (hx u hu).2.1
          (by linarith : (j:ℝ)*w+1+η₂ ≤ (j:ℝ)*w+1+(w+η₁))
        convert mul_le_mul (mul_le_mul_of_nonneg_left hv2 (by positivity : 0 ≤ C_D*ε^χ)) hxp
          (Real.rpow_nonneg (abs_nonneg u) _) (by positivity : 0 ≤ C_D*ε^χ*V) using 1; ring_nf)
      (fun j hj hjm => by
        have heq := Cm232.normal_sub hD j (hlogδ.of_le (by norm_cast; omega))
          (hlogε.of_le (by norm_cast; omega)) (x := (u,V)) ⟨huQ u hu,hVQ V hV⟩
        dsimp only at heq
        rw [← heq]
        simpa only [one_mul,mul_assoc] using (hboot u hu V hV j (by omega)).2.1)
      (fun j hj hjm => by
        have heq := Cm232.normal_sub hD j (hsδ.2.2.2.2.1.of_le (by norm_cast; omega))
          (hsε.2.2.2.2.1.of_le (by norm_cast; omega)) (x := (u,V)) ⟨huQ u hu,hVQ V hV⟩
        dsimp only at heq
        rw [← heq]
        have hp := Real.rpow_le_rpow_of_exponent_ge (hx u hu).1 (hx u hu).2.1
          (by linarith : (j:ℝ)*w+η₂ ≤ (j:ℝ)*w+η₄)
        apply (hlow u hu V hV j (by omega)).trans
        simpa only [one_mul,mul_assoc] using mul_le_mul
          (mul_le_mul_of_nonneg_left (hvpow V hV) (Real.rpow_nonneg hε.le χ)) hp
          (Real.rpow_nonneg (abs_nonneg u) _) (mul_nonneg (Real.rpow_nonneg hε.le χ) hV.1))
    have heq := Cm232.normal_sub hD (m+2) (hsδ.2.2.2.1.of_le (by norm_cast; omega))
      (hsε.2.2.2.1.of_le (by norm_cast; omega)) (x := (u,V)) ⟨huQ u hu,hVQ V hV⟩
    dsimp only at heq
    rw [← heq] at hh
    have hCK : C m ≤ K := by
      have hh := Finset.single_le_sum (fun j (_ : j ∈ Finset.range (k+1)) => hC j)
        (show m ∈ Finset.range (k+1) by simp only [Finset.mem_range]; omega)
      dsimp [K]; linarith
    have heC : (2:ℝ)^m*(L*C_D+R*1)+
        (2:ℝ)^m*(R*((2:ℝ)^m*(P*1+P*1))+((2:ℝ)^m*P*P)*C_D) = C m := by
      dsimp [C]; ring
    rw [heC] at hh
    apply hh.trans
    calc
      C m*(ε^χ*V)*|u|^(((m:ℝ)+2)*w+1+η₂) = C m*ε^χ*V*|u|^(((m:ℝ)+2)*w+1+η₂) := by ring
      _ ≤ _ := by gcongr
  have hfirst (u : ℝ) (hu : u ∈ Icc a (-ε)) (V : ℝ) (hV : V ∈ Icc 0 t) :
      |partialV D Δr (u,V)| ≤ K*ε^χ*V^2*|u|^(2*w+1+η₂) := by
    have hreg : ContDiffOn ℝ 1 (partialV D Δr) D :=
      Calc.contDiffOn_partialV hD (hΔr.of_le (by norm_cast; omega))
    have hd : ∀ t ∈ Icc 0 V, HasDerivWithinAt
        (fun s => partialV D Δr (u,s)) (partialV D (partialV D Δr) (u,t)) (Icc 0 V) t := by
      intro t ht
      exact (Calc.hasDerivWithinAt_slice_partialV (huQ u hu)
        (hreg.differentiableOn one_ne_zero (u,t) ⟨huQ u hu,ht.1,ht.2.trans (hV.2.trans htQ.2)⟩)).mono
          (Icc_subset_Icc le_rfl (hV.2.trans htQ.2))
    have hz' := (hpre u hu 0 (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl,htQ.1⟩) 1 (by omega)).1
    simp only [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,zero_mul,Function.iterate_one] at hz'
    have hzero := abs_eq_zero.mp (le_antisymm hz' (abs_nonneg _))
    have hh := vanishing_primitive_linear hV.1
      (by positivity : 0 ≤ K*ε^χ*|u|^(2*w+1+η₂)) hd hzero
      (fun t ht => by
        have hh := hsrc u hu t ⟨ht.1,ht.2.trans hV.2⟩ 0 (by omega)
        simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,Nat.cast_zero,zero_add,
          mul_assoc,mul_left_comm,mul_comm] using hh)
    convert hh using 1; ring
  have hall : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV D)^[i+1] Δr) (u,V)| ≤ K*ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₂) := by
    intro u hu V hV i hi
    have hV0 := hV.1
    by_cases hi0 : i=0
    · subst i
      simp only [Function.iterate_one,Nat.cast_zero,zero_add,one_mul]
      apply (hfirst u hu V hV).trans
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (by nlinarith [hV.1,hV.2.trans (htQ.2.trans hT1)] : V^2 ≤ V) (by positivity : 0 ≤ K*ε^χ))
        (Real.rpow_le_rpow_of_exponent_ge (hx u hu).1 (hx u hu).2.1 (by linarith : w+1+η₂ ≤ 2*w+1+η₂))
        (Real.rpow_nonneg (abs_nonneg u) _) (by positivity : 0 ≤ K*ε^χ*V)
    · have hh := hsrc u hu V hV (i-1) (by omega)
      have he : ((i-1:ℕ):ℝ)+2=(i:ℝ)+1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]; ring
      rwa [show i-1+2=i+1 by omega,he] at hh
  refine ⟨?_,hall,?_⟩
  · intro u hu V hV
    have hV0 := hV.1
    apply (hfirst u hu V hV).trans
    have hp := Real.rpow_le_rpow_of_exponent_ge (hx u hu).1 (hx u hu).2.1
      (by linarith : w+1+η₄ ≤ 2*w+1+η₂)
    have hvp : V^2 ≤ V^(3/2:ℝ) := by
      by_cases hV0 : V=0
      · subst V; norm_num
      · rw [← Real.rpow_natCast V 2]
        exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hV.1 (Ne.symm hV0))
          (hV.2.trans (htQ.2.trans hT1)) (by norm_num)
    calc
      _ ≤ K*ε^χ*V^(3/2:ℝ)*|u|^(w+1+η₄) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hvp (by positivity : 0 ≤ K*ε^χ)) hp
          (Real.rpow_nonneg (abs_nonneg u) _) (by positivity : 0 ≤ K*ε^χ*V^(3/2:ℝ))
      _ = K*ε^χ*V^(3/2:ℝ)*|u|^(w+1)*|u|^η₄ := by rw [Real.rpow_add (hx u hu).1]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg u) w)) (by positivity)
  · intro hsmall u hu V hV i hi
    have hs : K*|u|^(η₂-η₁) ≤ 1/2 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg u) (hx u hu).2.2
        (by linarith : 0 ≤ η₂-η₁)) hK.le).trans hsmall
    exact difference_a1_absorption hε.le (hx u hu).1 hV.1 hs (hall u hu V hV i hi)

end CriticalCollapse.ExtOwnerB

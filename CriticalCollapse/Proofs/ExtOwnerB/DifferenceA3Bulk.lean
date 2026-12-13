module

public import CriticalCollapse.Proofs.ExtOwnerB.EnergyCrossTerms
public import CriticalCollapse.Proofs.ExtOwnerB.EnergyCoefficients
public import CriticalCollapse.Proofs.ExtOwnerB.IncomingDifferenceBulk
public import CriticalCollapse.Proofs.ExtOwnerB.SourceCrossSum

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P5IMP-DA3, commutator bulk step (P51-P52-IMPROVE
section 4.2): all actual S1d–S4d terms obey the printed incoming-energy
scale. The finite commutator is retained through the highest allowed jet.
This is an analytic intermediate taking projections of LR and DF. -/
theorem difference_a3_bulk_bound {a ε T u V w χ η₁ η₃ η₄ L C_D : ℝ}
    {k i : ℕ} {r Φ F : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (ha : a < -ε) (hT : 0 < T)
    (hu : u ∈ Icc a (-ε)) (hV : V ∈ Icc 0 T) (hV1 : V ≤ 1)
    (hu1 : |u| ≤ 1) (hw : 1 ≤ w) (hη₁ : 0 ≤ η₁) (hη₃ : 0 ≤ η₃)
    (hL : 0 ≤ L) (hCD : 0 ≤ C_D) (hi : i+1 ≤ k)
    (hD : UniqueDiffOn ℝ (Icc a (-ε) ×ˢ Icc 0 T))
    (hΦ : ContDiffOn ℝ k Φ (Icc a (-ε) ×ˢ Icc 0 T))
    (hlog : ContDiffOn ℝ (k+1:ℕ) (fun p => Real.log (r p)) (Icc a (-ε) ×ˢ Icc 0 T))
    (hF : ContinuousOn F (Icc u (-ε) ×ˢ Icc 0 V))
    (hA3 : ∀ v ∈ Icc 0 V, ∀ m ≤ k-1,
      P51x289.incomingDifferenceEnergy (Icc a (-ε) ×ˢ Icc 0 T) Φ a ε m u v ≤
        ε^(2*χ)*v^2*|u|^(2*(m:ℝ)*w+2*η₃))
    (hA4 : ∀ m ≤ k-1,
      P51x289.outgoingDifferenceEnergy (Icc a (-ε) ×ˢ Icc 0 T) Φ ε m u V ≤
        ε^(2*χ)*V^2*|u|^(2*(m:ℝ)*w+2*η₄))
    (hα : ∀ s ∈ Icc u (-ε), ∀ v ∈ Icc 0 V, ∀ j ≤ k-1,
      |partialU (Icc a (-ε) ×ˢ Icc 0 T)
        ((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[j] (fun p => Real.log (r p))) (s,v)| ≤
          L*|s|^((j:ℝ)*w-1))
    (hβ : ∀ s ∈ Icc u (-ε), ∀ v ∈ Icc 0 V, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV (Icc a (-ε) ×ˢ Icc 0 T))^[j] (fun p => Real.log (r p))) (s,v)| ≤
        L*|s|^((j:ℝ)*w))
    (hDF : ∀ s ∈ Icc u (-ε), ∀ v ∈ Icc 0 V,
      |F (s,v)| ≤ C_D*ε^χ*v*|s|^(((i:ℝ)+1)*w+η₁-1)) :
    let D := Icc a (-ε) ×ˢ Icc 0 T
    let G := fun p => F p-Cm232.waveCommutator (Icc a (-ε)) D r Φ i p
    (∫ s in u..(-ε), ∫ v in 0..V,
      |partialU D ((partialV D)^[i] Φ) (s,v)*((partialV D)^[i+1] Φ) (s,v)|+
      |s| *|G (s,v)*partialU D ((partialV D)^[i] Φ) (s,v)|) ≤
      (1+C_D+(2:ℝ)^k*L)*ε^(2*χ)*V^(5/2:ℝ)*|u|^(2*(i:ℝ)*w+η₃)*(|u|^η₄+|u|^w) := by
  dsimp only
  let D := Icc a (-ε) ×ˢ Icc 0 T
  let R := Icc u (-ε) ×ˢ Icc 0 V
  let U := fun m => partialU D ((partialV D)^[m] Φ)
  let Z := fun m => ((partialV D)^[m+1] Φ)
  let α := fun j => partialU D ((partialV D)^[j+1] (fun p => Real.log (r p)))
  let β := fun j => ((partialV D)^[j+2] (fun p => Real.log (r p)))
  let H := fun j p => α j p*Z (i-(j+1)) p+β j p*U (i-(j+1)) p
  let X := fun p => F p-∑ j ∈ Finset.range i, (i.choose (j+1):ℝ)*H j p
  let A := ε^(2*χ)*V^(5/2:ℝ)*|u|^(2*(i:ℝ)*w+η₃+η₄)
  let B := ε^(2*χ)*V^3*|u|^((2*(i:ℝ)+1)*w+2*η₃)
  let M := ε^(2*χ)*V^(5/2:ℝ)*|u|^(2*(i:ℝ)*w+η₃)
  have hV0 : 0 ≤ V := hV.1
  have hx : 0 < |u| := abs_pos.mpr (hu.2.trans_lt (neg_neg_of_pos hε)).ne
  have hR : R ⊆ D := fun p hp => ⟨⟨hu.1.trans hp.1.1,hp.1.2⟩,hp.2.1,hp.2.2.trans hV.2⟩
  have hUc (m : ℕ) (hm : m+1 ≤ k) : ContinuousOn (U m) R :=
    (Calc.contDiffOn_partialU hD (Calc.contDiffOn_iterate_partialV hD m 1
      (hΦ.of_le (by exact_mod_cast (show 1+m ≤ k by omega))))).continuousOn.mono hR
  have hZc (m : ℕ) (hm : m+1 ≤ k) : ContinuousOn (Z m) R :=
    (Calc.contDiffOn_iterate_partialV hD (m+1) 0
      (hΦ.of_le (by exact_mod_cast (show 0+(m+1) ≤ k by omega)))).continuousOn.mono hR
  have hαc (j : ℕ) (hj : j < i) : ContinuousOn (α j) R :=
    (Calc.contDiffOn_partialU hD (Calc.contDiffOn_iterate_partialV hD (j+1) 1
      (hlog.of_le (by exact_mod_cast (show 1+(j+1) ≤ k+1 by omega))))).continuousOn.mono hR
  have hβc (j : ℕ) (hj : j < i) : ContinuousOn (β j) R :=
    (Calc.contDiffOn_iterate_partialV hD (j+2) 0
      (hlog.of_le (by exact_mod_cast (show 0+(j+2) ≤ k+1 by omega)))).continuousOn.mono hR
  have hcross (l : ℕ) (hl : l+1 ≤ k) := difference_energy_cross_terms hε ha hT hu hV hi hl hD hΦ
    (fun v hv m hm => hA3 v hv m (by simp only [Finset.mem_insert,Finset.mem_singleton] at hm; rcases hm with rfl|rfl <;> omega))
    (hA4 l (by omega))
  have hHc : ∀ j ∈ Finset.range i, ContinuousOn (H j) R := by
    intro j hj
    have hji := Finset.mem_range.mp hj
    exact ((hαc j hji).mul (hZc _ (by omega))).add ((hβc j hji).mul (hUc _ (by omega)))
  have hXc : ContinuousOn X R := hF.sub (continuousOn_finsetSum _
    (fun j hj => continuousOn_const.mul (hHc j hj)))
  have hHbound : ∀ j ∈ Finset.range i,
      (∫ s in u..(-ε), ∫ v in 0..V, |s| *|H j (s,v)*U i (s,v)|) ≤ L*(A+B) := by
    intro j hj
    have hji := Finset.mem_range.mp hj
    let l := i-(j+1)
    have hl : l+1 ≤ k := by dsimp [l]; omega
    have hcast : (j:ℝ)+1+(l:ℝ) = (i:ℝ) := by exact_mod_cast (show j+1+l=i by dsimp [l]; omega)
    have hc := hcross l hl
    have hc1 : (∫ s in u..(-ε), ∫ v in 0..V, |Z l (s,v)*U i (s,v)|) ≤
        ε^(2*χ)*V^(5/2:ℝ)*|u|^(((i:ℝ)+(l:ℝ))*w+η₃+η₄) := by
      simpa only [mul_comm] using hc.1
    have hc2 : (∫ s in u..(-ε), ∫ v in 0..V, |s| *|U l (s,v)*U i (s,v)|) ≤
        ε^(2*χ)*V^3*|u|^(((i:ℝ)+(l:ℝ))*w+2*η₃) := by
      simpa only [mul_comm] using hc.2
    have ha := mixed_coefficient_cross_bound hu.2 (neg_neg_of_pos hε) hV.1 hL
      (show 0 ≤ ((j:ℝ)+1)*w by positivity) (hαc j hji) (hZc l hl) (hUc i hi)
      (fun s hs v hv => by simpa only [Nat.cast_add,Nat.cast_one] using hα s hs v hv (j+1) (by omega))
    have hb := pure_coefficient_cross_bound hu.2 (neg_neg_of_pos hε) hV.1 hL
      (show 0 ≤ ((j:ℝ)+2)*w by positivity) (hβc j hji) (hUc l hl) (hUc i hi)
      (fun s hs v hv => by simpa only [Nat.cast_add,Nat.cast_ofNat] using hβ s hs v hv (j+2) (by omega) (by omega))
    have haB : (∫ s in u..(-ε), ∫ v in 0..V, |s| *|α j (s,v)*Z l (s,v)*U i (s,v)|) ≤ L*A := by
      apply ha.trans
      apply (mul_le_mul_of_nonneg_left hc1 (by positivity : 0 ≤ L*|u|^(((j:ℝ)+1)*w))).trans_eq
      dsimp only [A]
      rw [show L*|u|^(((j:ℝ)+1)*w)*(ε^(2*χ)*V^(5/2:ℝ)*|u|^(((i:ℝ)+(l:ℝ))*w+η₃+η₄)) =
        L*ε^(2*χ)*V^(5/2:ℝ)*(|u|^(((j:ℝ)+1)*w)*|u|^(((i:ℝ)+(l:ℝ))*w+η₃+η₄)) by ring,
        ← Real.rpow_add hx]
      rw [show ((j:ℝ)+1)*w+(((i:ℝ)+(l:ℝ))*w+η₃+η₄) = 2*(i:ℝ)*w+η₃+η₄ by nlinarith [hcast]]
      ring
    have hbB : (∫ s in u..(-ε), ∫ v in 0..V, |s| *|β j (s,v)*U l (s,v)*U i (s,v)|) ≤ L*B := by
      apply hb.trans
      apply (mul_le_mul_of_nonneg_left hc2 (by positivity : 0 ≤ L*|u|^(((j:ℝ)+2)*w))).trans_eq
      dsimp only [B]
      rw [show L*|u|^(((j:ℝ)+2)*w)*(ε^(2*χ)*V^3*|u|^(((i:ℝ)+(l:ℝ))*w+2*η₃)) =
        L*ε^(2*χ)*V^3*(|u|^(((j:ℝ)+2)*w)*|u|^(((i:ℝ)+(l:ℝ))*w+2*η₃)) by ring,
        ← Real.rpow_add hx]
      rw [show ((j:ℝ)+2)*w+(((i:ℝ)+(l:ℝ))*w+2*η₃) = (2*(i:ℝ)+1)*w+2*η₃ by nlinarith [hcast]]
      ring
    let f := fun p : ℝ × ℝ => |p.1| *|α j p*Z l p*U i p|
    let g := fun p : ℝ × ℝ => |p.1| *|β j p*U l p*U i p|
    have hf : ContinuousOn f R := continuous_fst.abs.continuousOn.mul (((hαc j hji).mul (hZc l hl)).mul (hUc i hi)).abs
    have hg : ContinuousOn g R := continuous_fst.abs.continuousOn.mul (((hβc j hji).mul (hUc l hl)).mul (hUc i hi)).abs
    have hh := rectangle_integral_mono hu.2 hV.1
      (continuous_fst.abs.continuousOn.mul ((hHc j hj).mul (hUc i hi)).abs) (hf.add hg) (by
        intro p hp
        change |p.1| *|(α j p*Z l p+β j p*U l p)*U i p| ≤ f p+g p
        rw [add_mul]
        dsimp only [f,g]
        simpa only [mul_add] using mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg p.1))
    change (∫ s in u..(-ε), ∫ v in 0..V, |s| *|H j (s,v)*U i (s,v)|) ≤
      ∫ s in u..(-ε), ∫ v in 0..V, f (s,v)+g (s,v) at hh
    rw [rectangle_integral_add hu.2 hV.1 hf hg] at hh
    change (∫ s in u..(-ε), ∫ v in 0..V, |s| *|H j (s,v)*U i (s,v)|) ≤ _ at hh
    exact hh.trans (by dsimp only [f,g] at *; linarith)
  have hcsum : (∑ j ∈ Finset.range i, (i.choose (j+1):ℝ)) ≤ (2:ℝ)^k := by
    have he := Nat.sum_range_choose i
    have hsum : (∑ j ∈ Finset.range i, (i.choose (j+1):ℝ)) ≤ (2:ℝ)^i := by
      have hh : (∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)) = (2:ℝ)^i := by exact_mod_cast he
      rw [Finset.sum_range_succ'] at hh
      simp only [Nat.choose_zero_right,Nat.cast_one] at hh
      linarith
    exact hsum.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hForce := difference_forcing_incoming_cross hε ha hu hV hi hw hη₁ hCD hD hΦ hF
    (fun v hv => hA3 v hv i (by omega)) hDF
  have hsource := rectangle_source_cross_sum (Finset.range i) (fun j => (i.choose (j+1):ℝ))
    X F (U i) H hu.2 hV.1 (show 0 ≤ L*(A+B) by dsimp [A,B]; positivity)
    (fun j _ => Nat.cast_nonneg _) hcsum hXc hF (hUc i hi) hHc (fun _ _ => rfl) hForce hHbound
  have heq : ∀ p ∈ R, X p = F p-Cm232.waveCommutator (Icc a (-ε)) D r Φ i p := by
    intro p hp
    dsimp only [X]
    unfold Cm232.waveCommutator
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [H,α,β,Z,U]
    rw [Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc ha) hD
      (hΦ.of_le (by exact_mod_cast (show i-(j+1)+1 ≤ k by omega))) (hR hp)]
  have hA : A = M*|u|^η₄ := by dsimp only [A,M]; rw [Real.rpow_add hx]; ring
  have hB : B ≤ M*|u|^w := by
    have hp := Real.rpow_le_rpow_of_exponent_ge hx hu1
      (show 2*(i:ℝ)*w+η₃+w ≤ (2*(i:ℝ)+1)*w+2*η₃ by linarith)
    have hv : V^3 ≤ V^(5/2:ℝ) := by
      by_cases hz : V=0
      · subst V; norm_num
      · rw [← Real.rpow_natCast V 3]
        exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hV.1 (Ne.symm hz)) hV1 (by norm_num)
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hv (by positivity)) hp (by positivity) (by positivity)).trans_eq
    dsimp only [M]
    rw [Real.rpow_add hx]
    ring
  have hFsmall : C_D*ε^(2*χ)*V^3*|u|^((2*(i:ℝ)+1)*w+η₁+η₃) ≤ C_D*M*|u|^w := by
    have hp := Real.rpow_le_rpow_of_exponent_ge hx hu1
      (show 2*(i:ℝ)*w+η₃+w ≤ (2*(i:ℝ)+1)*w+η₁+η₃ by linarith)
    have hv : V^3 ≤ V^(5/2:ℝ) := by
      by_cases hz : V=0
      · subst V; norm_num
      · rw [← Real.rpow_natCast V 3]
        exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hV.1 (Ne.symm hz)) hV1 (by norm_num)
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hv (by positivity)) hp (by positivity) (by positivity)).trans_eq
    dsimp only [M]
    rw [Real.rpow_add hx]
    ring
  have hcont : ContinuousOn (fun p => |U i p*Z i p|) R := ((hUc i hi).mul (hZc i hi)).abs
  have hsum := rectangle_integral_add hu.2 hV.1 hcont
    (continuous_fst.abs.continuousOn.mul (hXc.mul (hUc i hi)).abs)
  dsimp only [Pi.mul_apply,Pi.add_apply] at hsum
  have hrewrite : (∫ s in u..(-ε), ∫ v in 0..V,
      |U i (s,v)*Z i (s,v)|+|s| *|X (s,v)*U i (s,v)|) ≤
      (1+C_D+(2:ℝ)^k*L)*M*(|u|^η₄+|u|^w) := by
    rw [hsum]
    have h1 : (∫ s in u..(-ε), ∫ v in 0..V, |U i (s,v)*Z i (s,v)|) ≤ A := by
      dsimp only [A]
      convert (hcross i hi).1 using 1; congr 2; ring
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hAw : 0 ≤ M*|u|^η₄ := by positivity
    have hBw : 0 ≤ M*|u|^w := by positivity
    have hcs : 0 ≤ (2:ℝ)^k*L := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (le_of_eq hA) hB) hcs,
      mul_nonneg hCD hAw]
  apply le_trans _ (by convert hrewrite using 1; dsimp [M]; ring)
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hu.2] at hs
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le hV.1] at hv
  dsimp only [U,Z]
  rw [heq (s,v) ⟨hs,hv⟩]

end CriticalCollapse.ExtOwnerB

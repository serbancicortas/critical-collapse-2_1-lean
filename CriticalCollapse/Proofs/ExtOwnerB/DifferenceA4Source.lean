module

public import CriticalCollapse.Proofs.ExtOwnerB.SourceSquares
public import CriticalCollapse.Proofs.ExtOwnerB.CoefficientSquares
public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceA4Scales

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P5IMP-DA4, commutator square bulk
(P51-P52-IMPROVE section 4.1): the actual source square is controlled by
DF, A3d and improved lower outgoing energies. This analytic intermediate
supplies the triangular induction without using A4d on the right side. -/
theorem difference_a4_source_bound {a ε T u V w χ η₁ η₃ L C_D K : ℝ}
    {k i : ℕ} {r Φ F : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (ha : a < -ε)
    (hu : u ∈ Icc a (-ε)) (hV : V ∈ Icc 0 T) (hV1 : V ≤ 1)
    (hu1 : |u| ≤ 1) (hw : 1 ≤ w) (hχ : 0 ≤ χ) (hη₁ : 0 ≤ η₁) (hη₃ : 0 ≤ η₃)
    (hL : 0 ≤ L) (hCD : 0 ≤ C_D) (hK : 0 ≤ K) (hi : i+1 ≤ k)
    (hD : UniqueDiffOn ℝ (Icc a (-ε) ×ˢ Icc 0 T))
    (hΦ : ContDiffOn ℝ k Φ (Icc a (-ε) ×ˢ Icc 0 T))
    (hlog : ContDiffOn ℝ (k+1:ℕ) (fun p => Real.log (r p)) (Icc a (-ε) ×ˢ Icc 0 T))
    (hF : ContinuousOn F (Icc u (-ε) ×ˢ Icc 0 V))
    (hA3 : ∀ v ∈ Icc 0 V, ∀ m ≤ k-1,
      P51x289.incomingDifferenceEnergy (Icc a (-ε) ×ˢ Icc 0 T) Φ a ε m u v ≤
        ε^(2*χ)*v^2*|u|^(2*(m:ℝ)*w+2*η₃))
    (hLower : ∀ m < i,
      P51x289.outgoingDifferenceEnergy (Icc a (-ε) ×ˢ Icc 0 T) Φ ε m u V ≤
        K*ε^(2*χ)*V^2*|u|^(2*((m:ℝ)+1)*w-2*χ))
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
    (∫ s in u..(-ε), ∫ v in 0..V, |s| *(G (s,v))^2) ≤
      (2*C_D^2+4*(i:ℝ)^2*((2:ℝ)^k)^2*L^2*(K+1))*
        (ε^(2*χ)*V^2*|u|^(2*((i:ℝ)+1)*w-2*χ)) := by
  dsimp only
  let D := Icc a (-ε) ×ˢ Icc 0 T
  let R := Icc u (-ε) ×ˢ Icc 0 V
  let U := fun m => partialU D ((partialV D)^[m] Φ)
  let Z := fun m => ((partialV D)^[m+1] Φ)
  let α := fun j => partialU D ((partialV D)^[j+1] (fun p => Real.log (r p)))
  let β := fun j => ((partialV D)^[j+2] (fun p => Real.log (r p)))
  let f := fun j p => α j p*Z (i-(j+1)) p
  let g := fun j p => β j p*U (i-(j+1)) p
  let H := fun j p => f j p+g j p
  let B := ε^(2*χ)*V^2*|u|^(2*((i:ℝ)+1)*w-2*χ)
  let X := fun p => F p-∑ j ∈ Finset.range i, (i.choose (j+1):ℝ)*H j p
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
  have hf : ∀ j ∈ Finset.range i, ContinuousOn (f j) R := fun j hj =>
    (hαc j (Finset.mem_range.mp hj)).mul (hZc _ (by have := Finset.mem_range.mp hj; omega))
  have hg : ∀ j ∈ Finset.range i, ContinuousOn (g j) R := fun j hj =>
    (hβc j (Finset.mem_range.mp hj)).mul (hUc _ (by have := Finset.mem_range.mp hj; omega))
  have hX : ContinuousOn X R := hF.sub (continuousOn_finsetSum _
    (fun j hj => continuousOn_const.mul ((hf j hj).add (hg j hj))))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hfB : ∀ j ∈ Finset.range i,
      (∫ s in u..(-ε), ∫ v in 0..V, |s| *(f j (s,v))^2) ≤ L^2*K*B := by
    intro j hj
    have hji := Finset.mem_range.mp hj
    let l := i-(j+1)
    have hl : l < i := by dsimp [l]; omega
    have hcast : (j:ℝ)+1+(l:ℝ) = (i:ℝ) := by exact_mod_cast (show j+1+l=i by dsimp [l]; omega)
    have hbulk : (∫ s in u..(-ε), ∫ v in 0..V, |s|⁻¹*(Z l (s,v))^2) ≤
        K*ε^(2*χ)*V^2*|u|^(2*((l:ℝ)+1)*w-2*χ) := by
      have hout := hLower l hl
      unfold P51x289.outgoingDifferenceEnergy at hout
      have hp : 0 ≤ ∫ v in 0..V, (((partialV D)^[l+1] Φ) (u,v))^2 :=
        intervalIntegral.integral_nonneg_of_forall hV.1 (fun v => sq_nonneg _)
      dsimp only [Z]
      linarith
    have hh := mixed_coefficient_square_bound hu.2 (neg_neg_of_pos hε) hV.1 hL
      (show 0 ≤ ((j:ℝ)+1)*w by positivity) (hαc j hji) (hZc l (by omega))
      (fun s hs v hv => by simpa only [Nat.cast_add,Nat.cast_one] using hα s hs v hv (j+1) (by omega))
    apply hh.trans
    apply (mul_le_mul_of_nonneg_left hbulk (by positivity : 0 ≤ L^2*|u|^(2*(((j:ℝ)+1)*w)))).trans_eq
    dsimp only [B]
    rw [show L^2*|u|^(2*(((j:ℝ)+1)*w))*(K*ε^(2*χ)*V^2*|u|^(2*((l:ℝ)+1)*w-2*χ)) =
      L^2*K*ε^(2*χ)*V^2*(|u|^(2*(((j:ℝ)+1)*w))*|u|^(2*((l:ℝ)+1)*w-2*χ)) by ring,
      ← Real.rpow_add hx,
      show 2*(((j:ℝ)+1)*w)+(2*((l:ℝ)+1)*w-2*χ) = 2*((i:ℝ)+1)*w-2*χ by nlinarith [hcast]]
    ring
  have hgB : ∀ j ∈ Finset.range i,
      (∫ s in u..(-ε), ∫ v in 0..V, |s| *(g j (s,v))^2) ≤ L^2*B := by
    intro j hj
    have hji := Finset.mem_range.mp hj
    let l := i-(j+1)
    have hcast : (j:ℝ)+1+(l:ℝ) = (i:ℝ) := by exact_mod_cast (show j+1+l=i by dsimp [l]; omega)
    have hin := difference_incoming_square_bulk hε ha hu hV (by dsimp [l]; omega : l+1 ≤ k) hD hΦ
      (fun v hv => hA3 v hv l (by dsimp [l]; omega))
    have hh := pure_coefficient_square_bound hu.2 (neg_neg_of_pos hε) hV.1 hL
      (show 0 ≤ ((j:ℝ)+2)*w by positivity) (hβc j hji) (hUc l (by dsimp [l]; omega))
      (fun s hs v hv => by simpa only [Nat.cast_add,Nat.cast_ofNat] using hβ s hs v hv (j+2) (by omega) (by omega))
    apply hh.trans
    apply (mul_le_mul_of_nonneg_left hin (by positivity : 0 ≤ L^2*|u|^(2*(((j:ℝ)+2)*w)))).trans
    have he : |u|^(2*(((j:ℝ)+2)*w))*(ε^χ*V^(3/2:ℝ)*|u|^((l:ℝ)*w+η₃))^2 =
        ε^(2*χ)*V^3*|u|^(2*((i:ℝ)+1)*w+2*η₃) := by
      have hV3 : (V^(3/2:ℝ))^2 = V^3 := by
        rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hV.1]; norm_num
      have hεsq : (ε^χ)^2 = ε^(2*χ) := by
        rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hε.le]; congr 1; ring
      have hxsq : (|u|^((l:ℝ)*w+η₃))^2 = |u|^(2*((l:ℝ)*w+η₃)) := by
        rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hx.le]; congr 1; ring
      rw [mul_pow,mul_pow,hV3,hεsq,hxsq,
        show |u|^(2*(((j:ℝ)+2)*w))*(ε^(2*χ)*V^3*|u|^(2*((l:ℝ)*w+η₃))) =
          ε^(2*χ)*V^3*(|u|^(2*(((j:ℝ)+2)*w))*|u|^(2*((l:ℝ)*w+η₃))) by ring,
        ← Real.rpow_add hx,
        show 2*(((j:ℝ)+2)*w)+2*((l:ℝ)*w+η₃) = 2*((i:ℝ)+1)*w+2*η₃ by nlinarith [hcast]]
    have hc := difference_cubic_scale_bound (χ := χ) hε.le ⟨hV.1,hV1⟩ hx hu1
      (show 2*((i:ℝ)+1)*w-2*χ ≤ 2*((i:ℝ)+1)*w+2*η₃ by linarith)
    have he' : L^2*|u|^(2*(((j:ℝ)+2)*w))*(ε^χ*V^(3/2:ℝ)*|u|^((l:ℝ)*w+η₃))^2 =
        L^2*(ε^(2*χ)*V^3*|u|^(2*((i:ℝ)+1)*w+2*η₃)) := by rw [mul_assoc,he]
    rw [he']
    exact mul_le_mul_of_nonneg_left hc (sq_nonneg L)
  have hForce := difference_forcing_square_bulk hu.2 (neg_neg_of_pos hε) hV.1 hε hw hη₁ hCD hF hDF
  have hForceB : (∫ s in u..(-ε), ∫ v in 0..V, |s| *(F (s,v))^2) ≤ C_D^2*B := by
    apply hForce.trans
    have he : (C_D*ε^χ*V^(3/2:ℝ)*|u|^(((i:ℝ)+1)*w+η₁))^2 =
        C_D^2*(ε^(2*χ)*V^3*|u|^(2*(((i:ℝ)+1)*w+η₁))) := by
      have hV3 : (V^(3/2:ℝ))^2 = V^3 := by
        rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hV.1]; norm_num
      have hεsq : (ε^χ)^2 = ε^(2*χ) := by
        rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hε.le]; congr 1; ring
      have hxsq : (|u|^(((i:ℝ)+1)*w+η₁))^2 = |u|^(2*(((i:ℝ)+1)*w+η₁)) := by
        rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hx.le]; congr 1; ring
      rw [mul_pow,mul_pow,mul_pow,hV3,hεsq,hxsq]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (difference_cubic_scale_bound (χ := χ) hε.le ⟨hV.1,hV1⟩ hx hu1
      (show 2*((i:ℝ)+1)*w-2*χ ≤ 2*(((i:ℝ)+1)*w+η₁) by linarith)) (sq_nonneg C_D)
  have hh := rectangle_source_square_sum (Finset.range i) (fun j => (i.choose (j+1):ℝ))
    X F f g (fun _ => L^2*K*B) (fun _ => L^2*B) hu.2 hV.1 hX hF hf hg
    (fun _ _ => rfl) hForceB hfB hgB
  have hcoeff : ∀ j, (i.choose (j+1):ℝ)^2 ≤ ((2:ℝ)^k)^2 := by
    intro j
    have hc : (i.choose (j+1):ℝ) ≤ (2:ℝ)^i := by exact_mod_cast Nat.choose_le_two_pow i (j+1)
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : i ≤ k)
    exact sq_le_sq₀ (Nat.cast_nonneg _) (by positivity) |>.2 (hc.trans hp)
  have hsum : (∑ j ∈ Finset.range i, (i.choose (j+1):ℝ)^2*(L^2*K*B+L^2*B)) ≤
      (i:ℝ)*((2:ℝ)^k)^2*L^2*(K+1)*B := by
    calc
      _ ≤ ∑ j ∈ Finset.range i, ((2:ℝ)^k)^2*(L^2*K*B+L^2*B) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hcoeff j) (by positivity))
      _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
  simp only [Finset.card_range] at hh
  have hbound := hh.trans (add_le_add (le_refl (2*(C_D^2*B)))
    (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 4*(i:ℝ))))
  have heq : ∀ p ∈ R, X p = F p-Cm232.waveCommutator (Icc a (-ε)) D r Φ i p := by
    intro p hp
    dsimp only [X]
    unfold Cm232.waveCommutator
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [H,f,g,α,β,Z,U]
    rw [Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc ha) hD
      (hΦ.of_le (by exact_mod_cast (show i-(j+1)+1 ≤ k by omega))) (hR hp)]
  apply le_trans _ (by convert hbound using 1; dsimp only [B]; ring)
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hu.2] at hs
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le hV.1] at hv
  dsimp only
  rw [heq (s,v) ⟨hs,hv⟩]

end CriticalCollapse.ExtOwnerB

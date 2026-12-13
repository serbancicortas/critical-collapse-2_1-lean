module

public import CriticalCollapse.Proofs.ExtOwnerB.CrossIntegrals
public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceFlux
public import CriticalCollapse.Proofs.P51x289.Bootstrap
public import CriticalCollapse.Proofs.P5a288.Energies

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P5IMP-DA2, weight identity (source L2198–2201):
the difference energy weight is the square of its scalar amplitude. -/
theorem difference_energy_square {ε χ V x e : ℝ} (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    ε^(2*χ)*V^2*x^(2*e) = (ε^χ*V*x^e)^2 := by
  rw [show 2*χ = χ*2 by ring,Real.rpow_mul hε,Real.rpow_two,
    show 2*e = e*2 by ring,Real.rpow_mul hx,Real.rpow_two]
  ring

/-- Graph node P5IMP-DA2, scalar cross terms
(P51-P52-IMPROVE section 4.3): the actual normal and mixed scalar jets,
with A3d/A4d, give both integral estimates in each binomial summand.
The integration rectangle may be degenerate; derivatives remain on the
original nondegenerate solution rectangle. -/
theorem difference_scalar_cross_bounds {a₀ a ε T t u V w χ η₃ η₄ P Q : ℝ}
    {k i j : ℕ} {φδ φε Φ : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (ha₀ : a₀ < -ε) (ha₀1 : |a₀| ≤ 1) (_hT : 0 < T)
    (ha : a ∈ Icc a₀ (-ε)) (ht : t ∈ Icc 0 T)
    (hu : u ∈ Icc a (-ε)) (hV : V ∈ Icc 0 t)
    (hw : 1 ≤ w) (hη₃ : 0 ≤ η₃) (hη₄ : 0 < η₄)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hk : 2 ≤ k) (hi : i ≤ k-1) (hj : j ≤ i)
    (hD : UniqueDiffOn ℝ (Icc a₀ (-ε) ×ˢ Icc 0 T))
    (hφδ : ContDiffOn ℝ k φδ (Icc a₀ (-ε) ×ˢ Icc 0 T))
    (hφε : ContDiffOn ℝ k φε (Icc a₀ (-ε) ×ˢ Icc 0 T))
    (hΦ : ContDiffOn ℝ k Φ (Icc a₀ (-ε) ×ˢ Icc 0 T))
    (hdu : ∀ s ∈ Icc a (-ε), ∀ v ∈ Icc 0 t,
      |partialU (Icc a₀ (-ε) ×ˢ Icc 0 T)
        ((partialV (Icc a₀ (-ε) ×ˢ Icc 0 T))^[j] φδ) (s,v)| ≤ Q*|s|^((j:ℝ)*w-1))
    (hpure : ∀ s ∈ Icc a (-ε), ∀ v ∈ Icc 0 t,
      |((partialV (Icc a₀ (-ε) ×ˢ Icc 0 T))^[i-j+1] φε) (s,v)| ≤ P*|s|^((↑(i-j+1):ℝ)*w))
    (hA3 : ∀ v ∈ Icc 0 t,
      P51x289.incomingDifferenceEnergy (Icc a₀ (-ε) ×ˢ Icc 0 T) Φ a₀ ε j u v ≤
        ε^(2*χ)*v^2*|u|^(2*(j:ℝ)*w+2*η₃))
    (hA4 : ∀ s ∈ Icc a (-ε),
      P51x289.outgoingDifferenceEnergy (Icc a₀ (-ε) ×ˢ Icc 0 T) Φ ε (i-j) s V ≤
        ε^(2*χ)*V^2*|s|^(2*(↑(i-j):ℝ)*w+2*η₄)) :
    let D := Icc a₀ (-ε) ×ˢ Icc 0 T
    (|∫ s in u..(-ε), ∫ v in 0..V,
      partialU D ((partialV D)^[j] φδ) (s,v)*((partialV D)^[i-j+1] Φ) (s,v)| ≤
        (Q/η₄)*ε^χ*V^(3/2:ℝ)*|u|^((i:ℝ)*w+η₄)) ∧
    (|∫ s in u..(-ε), ∫ v in 0..V,
      ((partialV D)^[i-j+1] φε) (s,v)*partialU D ((partialV D)^[j] Φ) (s,v)| ≤
        P*ε^χ*V^2*|u|^(((i:ℝ)+1)*w)) := by
  dsimp only
  let D := Icc a₀ (-ε) ×ˢ Icc 0 T
  let R := Icc u (-ε) ×ˢ Icc 0 V
  have hR : R ⊆ D := fun p hp => ⟨⟨ha.1.trans (hu.1.trans hp.1.1),hp.1.2⟩,
    hp.2.1,hp.2.2.trans (hV.2.trans ht.2)⟩
  have hRQ : R ⊆ Icc a (-ε) ×ˢ Icc 0 t :=
    fun p hp => ⟨⟨hu.1.trans hp.1.1,hp.1.2⟩,hp.2.1,hp.2.2.trans hV.2⟩
  have hjk : j+1 ≤ k := by omega
  have hmk : i-j+1 ≤ k := by omega
  have hmixδ : ContinuousOn (partialU D ((partialV D)^[j] φδ)) R :=
    (Calc.contDiffOn_partialU hD (Calc.contDiffOn_iterate_partialV hD j 1
      (hφδ.of_le (by exact_mod_cast (show 1+j ≤ k by omega))))).continuousOn.mono hR
  have hmixΦ : ContinuousOn (partialU D ((partialV D)^[j] Φ)) R :=
    (Calc.contDiffOn_partialU hD (Calc.contDiffOn_iterate_partialV hD j 1
      (hΦ.of_le (by exact_mod_cast (show 1+j ≤ k by omega))))).continuousOn.mono hR
  have hpureε : ContinuousOn ((partialV D)^[i-j+1] φε) R :=
    (Calc.contDiffOn_iterate_partialV hD (i-j+1) 0
      (hφε.of_le (by exact_mod_cast (show 0+(i-j+1) ≤ k by omega)))).continuousOn.mono hR
  have hpureΦ : ContinuousOn ((partialV D)^[i-j+1] Φ) R :=
    (Calc.contDiffOn_iterate_partialV hD (i-j+1) 0
      (hΦ.of_le (by exact_mod_cast (show 0+(i-j+1) ≤ k by omega)))).continuousOn.mono hR
  have hu0 : u < 0 := hu.2.trans_lt (neg_neg_of_pos hε)
  have hx : 0 < |u| := abs_pos.mpr hu0.ne
  have hx1 : |u| ≤ 1 := by
    rw [abs_of_neg hu0,abs_of_neg (ha₀.trans (neg_neg_of_pos hε))] at *
    linarith [ha.1,hu.1]
  have hecast : (↑(i-j):ℝ) = (i:ℝ)-j := Nat.cast_sub hj
  have hemcast : (↑(i-j+1):ℝ) = (i:ℝ)-j+1 := by rw [Nat.cast_add,Nat.cast_one,hecast]
  constructor
  · have hL1 : ∀ s ∈ Icc u (-ε),
        (∫ v in 0..V, |((partialV D)^[i-j+1] Φ) (s,v)|) ≤
          ε^χ*V^(3/2:ℝ)*|s|^((↑(i-j):ℝ)*w+η₄) := by
      intro s hs
      have hsQ : s ∈ Icc a (-ε) := ⟨hu.1.trans hs.1,hs.2⟩
      have hflux := (P5a288.outgoing_flux_le_energyV D Φ (b := -ε) (u := s) hs.2 hV.1 (i-j)).trans (hA4 s hsQ)
      have he := difference_energy_square (χ := χ) (V := V) (e := (↑(i-j):ℝ)*w+η₄) hε.le (abs_nonneg s)
      have hf : (∫ v in 0..V, (((partialV D)^[i-j+1] Φ) (s,v))^2) ≤
          (ε^χ*|s|^((↑(i-j):ℝ)*w+η₄))^2*V^2 := by
        convert hflux using 1
        rw [show 2*(↑(i-j):ℝ)*w+2*η₄ = 2*((↑(i-j):ℝ)*w+η₄) by ring,he]
        ring
      have hh := integral_abs_three_halves hV.1 (show 0 ≤ ε^χ*|s|^((↑(i-j):ℝ)*w+η₄) by positivity)
        (hpureΦ.comp (continuous_const.prodMk continuous_id).continuousOn (fun v hv => ⟨hs,hv⟩)) hf
      simpa only [Function.comp_apply,id_eq,mul_assoc,mul_left_comm,mul_comm] using hh
    have hq : 0 < (i:ℝ)*w+η₄ := by nlinarith [(show (0:ℝ) ≤ i from Nat.cast_nonneg i)]
    have hh := mixed_pure_cross_integral hu.2 (neg_neg_of_pos hε) hV.1 hQ
      (Real.rpow_nonneg hε.le χ) hq
      (show (j:ℝ)*w-1+((↑(i-j):ℝ)*w+η₄) = (i:ℝ)*w+η₄-1 by rw [hecast]; ring)
      hmixδ hpureΦ
      (fun s hs v hv => hdu s ⟨hu.1.trans hs.1,hs.2⟩ v ⟨hv.1,hv.2.trans hV.2⟩) hL1
    apply hh.trans
    have hqi : η₄ ≤ (i:ℝ)*w+η₄ := by nlinarith [(show (0:ℝ) ≤ i from Nat.cast_nonneg i)]
    have hdiv : Q*ε^χ/((i:ℝ)*w+η₄) ≤ Q*ε^χ/η₄ :=
      div_le_div_of_nonneg_left (by positivity) hη₄ hqi
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hV.1 (3/2:ℝ)))
      (Real.rpow_nonneg hx.le ((i:ℝ)*w+η₄))
    convert hm using 1; ring
  · have hq : (1/2:ℝ) ≤ (↑(i-j+1):ℝ)*w := by
      have hm : (1:ℝ) ≤ (↑(i-j+1):ℝ) := by exact_mod_cast (show 1 ≤ i-j+1 by omega)
      nlinarith
    have hh := incoming_pure_cross_integral hu.2 (neg_neg_of_pos hε) hV.1 hP
      (Real.rpow_nonneg hε.le χ) hq hpureε hmixΦ
      (fun s hs v hv => hpure s ⟨hu.1.trans hs.1,hs.2⟩ v ⟨hv.1,hv.2.trans hV.2⟩)
      (by
        intro v hv
        have hh := hA3 v ⟨hv.1,hv.2.trans hV.2⟩
        unfold P51x289.incomingDifferenceEnergy at hh
        have heq : (∫ s in u..(-ε), |s| *(partialU D ((partialV D)^[j] Φ) (s,v))^2) =
            ∫ s in u..(-ε), |s| *(Cm232.mixedV (Icc a₀ (-ε)) D j Φ (s,v))^2 := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le hu.2] at hs
          dsimp only
          rw [Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc ha₀) hD
            (hΦ.of_le (by exact_mod_cast hjk))
            (show (s,v) ∈ D from ⟨⟨ha.1.trans (hu.1.trans hs.1),hs.2⟩,hv.1,hv.2.trans (hV.2.trans ht.2)⟩)]
        rw [heq]
        convert hh using 1
        rw [show 2*(j:ℝ)*w+2*η₃ = 2*((j:ℝ)*w+η₃) by ring,
          difference_energy_square hε.le (abs_nonneg u)])
    have he : (↑(i-j+1):ℝ)*w+((j:ℝ)*w+η₃) = ((i:ℝ)+1)*w+η₃ := by rw [hemcast]; ring
    rw [he] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)) (by positivity))

end CriticalCollapse.ExtOwnerB

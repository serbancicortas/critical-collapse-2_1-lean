module

public import CriticalCollapse.Proofs.C3Fwd.DpreProducts
public import CriticalCollapse.Proofs.C3Fwd.LapseNormal

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set

/-- Graph node P53G-DPRE, source bootstrap subrectangles: simultaneous D1–D3 (P52-GAPS L196–199):
on every positive-height bootstrap subrectangle of the actual common rectangle, including its outgoing edge, the original field equations, A1d,
A2d and the preliminary auxiliary scales imply all three preliminary
difference estimates. One coefficient is chosen before the rectangle,
epsilon, exponents and fields. Tangential zero jets follow from the
incoming normal jets; neither D2 nor D3 is an input. -/
theorem p53gDpre_preliminary_on_source_subrectangle (k : ℕ) (Λ B : ℝ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ a ε T b t χ w η₁ η₂ : ℝ,
      0 < ε → ε < -a → |a| ≤ 1 → 0 < T → T ≤ 1 →
      b ∈ Icc a (-ε) → 0 < t → t ≤ T → η₂ ≤ w+η₁ →
      ∀ Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ,
      let D := Icc a (-ε) ×ˢ Icc 0 T
      IsDoubleNullSolution k Λ D Ωδ rδ φδ →
      IsDoubleNullSolution k Λ D Ωε rε φε →
      (∀ u ∈ Icc a (-ε), ∀ j ≤ k,
        ((partialV D)^[j] (fun p => rδ p-rε p)) (u,0)=0) →
      (∀ u ∈ Icc b (-ε), ∀ V ∈ Icc 0 t,
        (Ωδ (u,V) ≤ B*|u|^(w-1) ∧ Ωε (u,V) ≤ B*|u|^(w-1)) ∧
        (∀ j : ℕ, 1 ≤ j → j+1 ≤ k →
          |((partialV D)^[j] (fun p => Real.log (Ωδ p))) (u,V)| ≤ B*|u|^((j:ℝ)*w) ∧
          |((partialV D)^[j] (fun p => Real.log (Ωε p))) (u,V)| ≤ B*|u|^((j:ℝ)*w)) ∧
        (∀ j : ℕ, j+1 ≤ k →
          |((partialV D)^[j] Ωε) (u,V)| ≤ B*|u|^((j:ℝ)*w+(w-1)) ∧
          |((partialV D)^[j] rδ) (u,V)| ≤ B*|u|^((j:ℝ)*w+1))) →
      (∀ u ∈ Icc b (-ε), ∀ V ∈ Icc 0 t, ∀ j : ℕ, j+1 ≤ k →
        |((partialV D)^[j+1] (fun p => rδ p-rε p)) (u,V)| ≤
          ε^χ*V*|u|^(((j:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[j] (fun p => Real.log (Ωδ p)-Real.log (Ωε p))) (u,V)| ≤
          ε^χ*V*|u|^((j:ℝ)*w+η₂)) →
      ∀ u ∈ Icc b (-ε), ∀ V ∈ Icc 0 t, ∀ i : ℕ, i+1 ≤ k →
        |((partialV D)^[i] (fun p => rδ p-rε p)) (u,V)| ≤
          C*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
        |((partialV D)^[i] (fun p => Ωδ p-Ωε p)) (u,V)| ≤
          C*ε^χ*V*|u|^((i:ℝ)*w+(w-1)+η₂) ∧
        |Cm232.mixedV (Icc a (-ε)) D i (fun p => rδ p-rε p) (u,V)| ≤
          C*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+η₂) := by
  obtain ⟨C₂,hC₂,hD2⟩ := p53gDpre_lapse_normal_difference (k-1) B B (by linarith) (by linarith)
  let A := max 1 C₂
  let C₃ := |Λ|/2*(2:ℝ)^k*A*B
  let C := max A C₃
  have hA : 1 ≤ A := le_max_left _ _
  have hC : 1 ≤ C := hA.trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro a ε T b t χ w η₁ η₂ hε hεa ha1 hT hT1 hb ht htT hη Ωδ rδ φδ Ωε rε φε
  dsimp only
  intro hsδ hsε hzero haux hboot u hu V hV i hi
  have huD : u ∈ Icc a (-ε) := ⟨hb.1.trans hu.1,hu.2⟩
  have hVD : V ∈ Icc 0 T := ⟨hV.1,hV.2.trans htT⟩
  let D := Icc a (-ε) ×ˢ Icc 0 T
  let R := fun p => rδ p-rε p
  have hab : a < -ε := by linarith
  have hD : UniqueDiffOn ℝ D := hsδ.2.1
  have hcl : D ⊆ closure (interior D) :=
    Cm232.product_subset_closure_interior ordConnected_Icc ordConnected_Icc
      ⟨a,left_mem_Icc.mpr hab.le,-ε,right_mem_Icc.mpr hab.le,hab.ne⟩
      ⟨0,left_mem_Icc.mpr hT.le,T,right_mem_Icc.mpr hT.le,hT.ne⟩
  have hu0 : u < 0 := by linarith [hu.2]
  have hx : 0 < |u| := abs_pos.mpr hu0.ne
  have hx1 : |u| ≤ 1 := by
    have ha0 : a < 0 := lt_trans hab (neg_neg_of_pos hε)
    rw [abs_of_neg ha0] at ha1
    rw [abs_of_neg hu0]
    linarith [huD.1]
  have htrace : ∀ v ∈ Icc 0 t, (u,v) ∈ D := fun v hv => ⟨huD,hv.1,hv.2.trans htT⟩
  have hR : ContDiffOn ℝ (k+1:ℕ) R D := hsδ.2.2.2.1.sub hsε.2.2.2.1
  have hpre₁ := p53gDpre_radius_from_bootstrap hD hε hR htrace
    (hzero u huD) (fun v hv j hj => (hboot u hu v hv j hj).1) V hV i hi
  have hpre₂ : ∀ v ∈ Icc 0 t, ∀ j : ℕ, j+1 ≤ k →
      |((partialV D)^[j] (fun p => Ωδ p-Ωε p)) (u,v)| ≤
        A*ε^χ*v*|u|^((j:ℝ)*w+(w-1)+η₂) := by
    intro v hv j hj
    have hh := hD2 D hD Ωδ Ωε
      (hsδ.2.2.1.of_le (by exact_mod_cast Nat.sub_le k 1))
      (hsε.2.2.1.of_le (by exact_mod_cast Nat.sub_le k 1))
      hsδ.2.2.2.2.2.1 hsε.2.2.2.2.2.1
      u t |u| ε χ (w-1) w η₂ ht hx hε htrace
      (fun v hv => (haux u hu v hv).1.1)
      (fun v hv => (haux u hu v hv).1.2)
      (fun v hv l hl hlk => ((haux u hu v hv).2.1 l hl (by have := hsδ.1; omega)).1)
      (fun v hv l hl hlk => ((haux u hu v hv).2.1 l hl (by have := hsδ.1; omega)).2)
      (fun v hv l hl => (hboot u hu v hv l (by have := hsδ.1; omega)).2)
      v hv j (by have := hsδ.1; omega)
    exact hh.trans (by gcongr <;> first | exact hv.1 | exact le_max_right _ _)
  have hzeroU : ∀ j : ℕ, j+1 ≤ k → partialU D ((partialV D)^[j] R) (u,0)=0 := by
    intro j hj
    exact Bt233.partialU_zero_on_trace (uniqueDiffOn_Icc hab)
      (fun (t : ℝ) (ht : t ∈ Icc a (-ε)) => show (t,(0:ℝ)) ∈ D from ⟨ht,⟨le_rfl,hT.le⟩⟩) (fun t ht => hzero t ht j (by omega)) huD
  have hpre₃ := p53gDpre_mixed_radius_weighted hsδ hsε hcl ht (htT.trans hT1) hx hx1 hε
    (by linarith : 0 ≤ A) (by linarith : 0 ≤ B) hη htrace (hzero u huD) hzeroU hpre₂
    (fun v hv j hj => ((haux u hu v hv).2.2 j hj).1)
    (fun v hv j hj => (hboot u hu v hv j hj).1) hA
    (fun v hv j hj => ((haux u hu v hv).2.2 j hj).2) V hV i hi
  have hm : Cm232.mixedV (Icc a (-ε)) D i R (u,V)=partialU D ((partialV D)^[i] R) (u,V) :=
    Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc hab) hD
      (hR.of_le (by exact_mod_cast (show i+1 ≤ k+1 by omega))) ⟨huD,hVD⟩
  refine ⟨hpre₁.trans ?_,(hpre₂ V hV i hi).trans ?_,?_⟩
  · have hW : 0 ≤ ε^χ*V^2*|u|^(((i:ℝ)+1)*w+1+η₁) := by positivity
    nlinarith
  · gcongr <;> first | exact hV.1 | exact le_max_left _ _
  · rw [hm]
    exact hpre₃.trans (by gcongr <;> first | exact hV.1 | exact le_max_right _ _)

end CriticalCollapse.C3Fwd

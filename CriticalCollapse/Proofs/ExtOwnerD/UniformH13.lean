module

public import CriticalCollapse.Proofs.ExtOwnerD.UniformMixed
public import CriticalCollapse.Proofs.ExtOwnerD.H13

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set P51x289

/-- Graph node P51E3-H4, uniform coefficient
step for H13: BASE gives all mixed scalar jets and their classical top
slice derivatives, with one coefficient fixed before n and kappa. -/
theorem p51e3H4_uniform_of_base (k : ℕ) (Λ C_B : ℝ)
    (hCB : 1 ≤ C_B) :
    ∃ H : ℝ, 0 < H ∧
    ∀ (n : ℕ) (κ : ℝ), ∀ uIn V₀ : ℝ, uIn < 0 → 0 < V₀ →
    |uIn| ≤ min (1/2) ((4*C_B)^(-(1/(Elem.b0c n^2+1)))) →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution k Λ (exterior uIn V₀) Ω2 r φ →
    let D := exterior uIn V₀
    let I := Ico uIn 0
    let w := Elem.b0c n^2+1
    (hP51E3Base : ∀ p ∈ D,
      (C_B⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C_B*|Real.log (-p.1)|) ∧
      (C_B⁻¹*|p.1|⁻¹ ≤ |partialU D φ p| ∧ |partialU D φ p| ≤ C_B*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) p| ≤ C_B*|p.1|^((j:ℝ)*w)) ∧
      |r p+p.1/2| ≤ C_B*|p.1|^(w+1) ∧
      |partialU D r p+1/2| ≤ C_B*|p.1|^w ∧
      |partialV D r p-(κ/2)*|p.1|^(w+1)| ≤ C_B*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] r) p| ≤ C_B*|p.1|^((i:ℝ)*w+1)) ∧
      (C_B⁻¹*|p.1|^(w-1) ≤ Ω2 p ∧ Ω2 p ≤ C_B*|p.1|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (Ω2 q))) p| ≤ C_B*|p.1|^((j:ℝ)*w))) →
    ∀ p ∈ D, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      HasDerivWithinAt (fun u => ((partialV D)^[j] φ) (u,p.2))
        (((partialV D)^[j-1] (Ode4.bn08PhiSource D r φ)) p) I p.1 ∧
      |Cm232.mixedV I D j φ p| ≤ H*|p.1|^((j:ℝ)*w-1) := by
  let C := 4*C_B+4
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hCp : 0 < C := by linarith
  have hBC : C_B ≤ C := by dsimp [C]; linarith
  have h4C : 4 ≤ C := by dsimp [C]; linarith
  obtain ⟨H,hH,hMixed⟩ := mixed_of_normal_jets k Λ C hC
  refine ⟨H,hH,?_⟩
  intro n κ uIn V₀ huIn hV₀ hcut Ω2 r φ hs
  dsimp only
  intro hBase
  let I := Ico uIn 0
  let J := Icc 0 V₀
  let D := exterior uIn V₀
  let w := Elem.b0c n^2+1
  have hw : 1 ≤ w := by dsimp [w]; nlinarith [sq_nonneg (Elem.b0c n)]
  have hIn : I.Nontrivial := by
    refine ⟨uIn,⟨le_rfl,huIn⟩,uIn/2,⟨by linarith,by linarith⟩,?_⟩
    linarith
  have hJn : J.Nontrivial := ⟨0,⟨le_rfl,hV₀.le⟩,V₀,⟨hV₀.le,le_rfl⟩,hV₀.ne⟩
  have hcollar := P51x289.p51e3Rpos_of_inputs n k κ C_B uIn V₀ hCB hcut Ω2 r φ hBase
  have hrpos : ∀ p ∈ D, 0 < r p := by
    intro p hp
    exact (div_pos (abs_pos.mpr hp.1.2.ne) (by norm_num)).trans_le (hcollar p hp).1
  have hx1 : ∀ u ∈ I, |u| ≤ 1 := by
    intro u hu
    have hIn0 : |uIn| ≤ 1/2 := hcut.trans (min_le_left _ _)
    rw [abs_of_neg hu.2,abs_of_neg huIn] at *
    linarith [hu.1]
  have hm : ∀ u ∈ I, ∀ V ∈ J,
      |Cm232.mixedV I D 0 φ (u,V)| ≤ H*|u|^(-1:ℝ) ∧
      ∀ j ≤ k, |Cm232.mixedV I D j φ (u,V)| ≤ H*|u|^((j:ℝ)*w-1) := by
    intro u hu V hV
    have hb := hMixed w I J ordConnected_Ico ordConnected_Icc hIn hJn
      (fun s hs => hs.2) Ω2 r φ hs hrpos V hV (by
        intro s hs'
        have hp : (s,V) ∈ D := ⟨hs',hV⟩
        obtain ⟨_h1,h2,h3,_h5,h6,_h7,h8,h10,h12⟩ := hBase (s,V) hp
        refine ⟨h2.2.trans (mul_le_mul_of_nonneg_right hBC (by positivity)),
          ?_,?_,?_,?_,?_,?_⟩
        · intro j hj hjk
          exact (h3 j hj hjk).trans (mul_le_mul_of_nonneg_right hBC (by positivity))
        · exact (div_le_div_of_nonneg_left (abs_nonneg s) (by norm_num : (0:ℝ)<4) h4C).trans
            (hcollar (s,V) hp).1
        · intro i hi
          exact (h8 i hi).trans (mul_le_mul_of_nonneg_right hBC (by positivity))
        · have ht := abs_add_le (partialU D r (s,V)+1/2) (-(1/2:ℝ))
          norm_num only [add_neg_cancel_right,abs_neg,abs_div,abs_one,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at ht
          have hx : 0 < |s| := abs_pos.mpr hs'.2.ne
          have hpw : |s|^w ≤ 1 := Real.rpow_le_one hx.le (hx1 s hs') (by linarith)
          have h6' : |partialU D r (s,V)+1/2| ≤ C_B :=
            h6.trans ((mul_le_mul_of_nonneg_left hpw (by linarith : 0 ≤ C_B)).trans_eq (by ring))
          change |partialU D r (s,V)| ≤ C
          dsimp [C]
          linarith
        · exact h10.2.trans (mul_le_mul_of_nonneg_right hBC (by positivity))
        · intro j hj hjk
          exact (h12 j hj hjk).trans (mul_le_mul_of_nonneg_right hBC (by positivity))) u hu
    refine ⟨?_,hb.2.1⟩
    simpa only [D,I,J,exterior,Nat.cast_zero,zero_mul,zero_sub] using hb.2.1 0 (by omega)
  intro p hp j hj hjk
  refine ⟨((P51x289.p51e3Mix ordConnected_Ico ordConnected_Icc hIn hJn hs hrpos).1 j hj hjk p hp).1,
    (hm p.1 hp.1 p.2 hp.2).2 j hjk⟩

/-- Graph node P51E3-H13: the scope-strict
H13 coefficient is chosen before n/kappa from BASE alone. The complete
H4 conclusion is now derived with the same parameter scope internally. -/
theorem p51e3H13_uniform_of_base (k : ℕ) (Λ C_B : ℝ)
    (hCB : 1 ≤ C_B) :
    ∃ K₁₃ : ℝ, 0 < K₁₃ ∧
    ∀ (n : ℕ) (κ : ℝ), ∀ uIn V₀ : ℝ, uIn < 0 → 0 < V₀ →
    |uIn| ≤ min (1/2) ((4*C_B)^(-(1/(Elem.b0c n^2+1)))) →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution k Λ (exterior uIn V₀) Ω2 r φ →
    let D := exterior uIn V₀
    let I := Ico uIn 0
    let w := Elem.b0c n^2+1
    (hP51E3Base : ∀ p ∈ D,
      (C_B⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C_B*|Real.log (-p.1)|) ∧
      (C_B⁻¹*|p.1|⁻¹ ≤ |partialU D φ p| ∧ |partialU D φ p| ≤ C_B*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) p| ≤ C_B*|p.1|^((j:ℝ)*w)) ∧
      |r p+p.1/2| ≤ C_B*|p.1|^(w+1) ∧
      |partialU D r p+1/2| ≤ C_B*|p.1|^w ∧
      |partialV D r p-(κ/2)*|p.1|^(w+1)| ≤ C_B*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] r) p| ≤ C_B*|p.1|^((i:ℝ)*w+1)) ∧
      (C_B⁻¹*|p.1|^(w-1) ≤ Ω2 p ∧ Ω2 p ≤ C_B*|p.1|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (Ω2 q))) p| ≤ C_B*|p.1|^((j:ℝ)*w))) →
    ∀ p ∈ D, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |Cm232.mixedV I D j (fun q => Real.log (Ω2 q)) p| ≤ K₁₃*|p.1|^((j:ℝ)*w-1) := by
  obtain ⟨H,hH,h4⟩ := p51e3H4_uniform_of_base k Λ C_B hCB
  obtain ⟨K,hK,h13⟩ := p51e3H13_of_inputs k Λ C_B (fun _ => H) hCB
  refine ⟨K,hK,?_⟩
  intro n κ uIn V₀ hu hV hcut Ω2 r φ hs
  dsimp only
  intro hBase
  exact h13 n κ uIn V₀ hu hV hcut Ω2 r φ hs hBase
    (h4 n κ uIn V₀ hu hV hcut Ω2 r φ hs hBase)

end CriticalCollapse.ExtOwnerD

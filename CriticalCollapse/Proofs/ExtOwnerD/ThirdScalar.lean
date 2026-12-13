module

public import CriticalCollapse.Proofs.ExtOwnerD.TopUndivided
public import CriticalCollapse.Proofs.ExtOwnerD.GeneralTransport
public import CriticalCollapse.Proofs.ExtOwnerD.RestrictedEquations

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Graph node P52P-TOP, quantitative scalar step: the third normal scalar derivative is controlled by lower
pure/mixed jets and L4 on the outgoing edge. The complete commuted
forcing and its integrating factor are derived from the solution. -/
theorem third_scalar_of_lower_jets (Λ β C M H : ℝ)
    (hβ : 1 ≤ β) (hC : 1 ≤ C) (hM : 0 ≤ M) (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (a b T : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ),
    a < b → b < 0 → 0 < T →
    let D := Icc a b ×ˢ Icc 0 T
    IsDoubleNullSolution 3 Λ D Ω2 r φ →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      |u|/C ≤ r (u,V) ∧ r (u,V) ≤ C*|u|) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      |((partialV D)^[j] r) (u,V)| ≤ C*|u|^((j:ℝ)*β+1)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
      |Cm232.mixedV (Icc a b) D j r (u,V)| ≤ M*|u|^((j:ℝ)*β)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
      |((partialV D)^[j] φ) (u,V)| ≤ C*|u|^((j:ℝ)*β)) →
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ j ≤ 2,
      |Cm232.mixedV (Icc a b) D j φ (u,V)| ≤ M*|u|^((j:ℝ)*β-1)) →
    (∀ V ∈ Icc 0 T, |((partialV D)^[3] φ) (b,V)| ≤ H*|b|^(3*β)) →
    ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      |((partialV D)^[3] φ) (u,V)| ≤ K*|u|^(3*β) := by
  let A := C*(10*C*M+3*M*C)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let K := C^2*(H+A)+1
  have hCp : 0 < C := by linarith
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro a b T Ω2 r φ hab hb hT
  dsimp only
  intro hs hrange hr hrU hφ hφU hedge
  let D := Icc a b ×ˢ Icc 0 T
  have hIn : (Icc a b).Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
  have hJn : (Icc 0 T).Nontrivial := ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  have hrpos : ∀ p ∈ D, 0 < r p := by
    intro p hp
    exact (div_pos (abs_pos.mpr (hp.1.2.trans_lt hb).ne) hCp).trans_le
      (hrange p.1 hp.1 p.2 hp.2).1
  have hIU := uniqueDiffOn_Icc hab
  have hres : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      |2*Cm232.mixedV (Icc a b) D 3 φ (u,V)+
        partialU D r (u,V)/r (u,V)*((partialV D)^[3] φ) (u,V)| ≤ A*|u|^(3*β-1) := by
    intro u hu V hV
    let x := |u|
    let t := x^β
    have hx : 0 < x := abs_pos.mpr (hu.2.trans_lt hb).ne
    have ht : 0 < t := Real.rpow_pos_of_pos hx _
    have hpow (j : ℕ) : t^j = x^((j:ℝ)*β) := by
      dsimp [t]
      rw [← Real.rpow_mul_natCast hx.le]
      congr 1
      ring
    have hscale (j : ℕ) : x*t^j = x^((j:ℝ)*β+1) := by
      rw [hpow,Real.rpow_add hx,Real.rpow_one]; ring
    have hscale' (j : ℕ) : t^j/x = x^((j:ℝ)*β-1) := by
      rw [hpow,Real.rpow_sub hx,Real.rpow_one]
    let jet := fun f j => ((partialV D)^[j] f) (u,V)
    let mix := fun f j => Cm232.mixedV (Icc a b) D j f (u,V)
    have he := (restricted_mixed_hierarchy ordConnected_Icc ordConnected_Icc
      hIn hJn hs hrpos (show (u,V) ∈ D from ⟨hu,hV⟩)).2.1 2 (by omega)
    have hr0 : mix r 0 = partialU D r (u,V) :=
      Cm232.mixedV_eq_partialU hIU hs.2.1 (hs.2.2.2.1.of_le (by norm_num)) ⟨hu,hV⟩
    have hh := third_scalar_undivided_bound hx ht.le hCp hM hM
      (jet r) (mix r) (jet φ) (mix φ)
      (hrange u hu V hV).1
      (by intro j hj hj3; rw [mul_assoc,hscale]; exact hr u hu V hV j hj hj3)
      (by intro j hj hj2; rw [hpow]; exact hrU u hu V hV j hj hj2)
      (by intro j hj hj2; rw [hpow]; exact hφ u hu V hV j hj hj2)
      (by intro j hj; rw [show M/x*t^j = M*(t^j/x) by ring,hscale']; exact hφU u hu V hV j hj)
      he
    dsimp only [jet,mix] at hh hr0
    rw [hr0] at hh
    apply hh.trans_eq
    change A/x*t^3 = A*x^(3*β-1)
    rw [show A/x*t^3 = A*(t^3/x) by ring,hscale']
    norm_num
  intro u hu V hV
  let g := fun s => ((partialV D)^[3] φ) (s,V)
  let dg := fun s => ((partialV D)^[2] (Ode4.bn08PhiSource D r φ)) (s,V)
  let dr := fun s => partialU D r (s,V)
  let f := fun s => 2*dg s+(dr s/r (s,V))*g s
  have hsub : Icc u b ⊆ Icc a b := Icc_subset_Icc hu.1 le_rfl
  have hdr : ∀ s ∈ Icc u b, HasDerivWithinAt (fun s => r (s,V)) (dr s) (Icc u b) s := by
    intro s hs'
    exact (Calc.hasDerivWithinAt_slice_partialU hV
      (hs.2.2.2.1.differentiableOn (by norm_num) (s,V) ⟨hsub hs',hV⟩)).mono hsub
  have hdg : ∀ s ∈ Icc u b, HasDerivWithinAt g (dg s) (Icc u b) s := by
    intro s hs'
    exact ((P51x289.p51e3Mix ordConnected_Icc ordConnected_Icc hIn hJn hs hrpos).1
      3 (by omega) (by omega) (s,V) ⟨hsub hs',hV⟩).1.mono hsub
  have hf : ∀ s ∈ Icc u b, |f s| ≤ A*|s|^(3*β-1) := by
    intro s hs'
    have hm := Cm232.scalar_mixed ordConnected_Icc ordConnected_Icc hIn hJn hs hrpos
      (i := 2) (by omega) (show (s,V) ∈ D from ⟨hsub hs',hV⟩)
    change Cm232.mixedV (Icc a b) D 3 φ (s,V) = dg s at hm
    dsimp only [f,dr,g]
    rw [← hm]
    exact hres s (hsub hs') V hV
  have ht := radius_transport_bound_general hu.2 hb hA
    (show 1 ≤ 3*β by linarith) hC hdr hdg
    (fun s hs' => (hrange s (hsub hs') V hV).1)
    (fun s hs' => (hrange s (hsub hs') V hV).2) hf (fun _ _ => rfl)
  have hbu : |b| ≤ |u| := by
    rw [abs_of_neg hb,abs_of_neg (hu.2.trans_lt hb)]; linarith [hu.2]
  have he : |g b| ≤ H*|u|^(3*β) := (hedge V hV).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg b) hbu (by linarith)) hH)
  have hbnd : |g u| ≤ C^2*(H+A)*|u|^(3*β) := by nlinarith [ht]
  exact hbnd.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by positivity))

end CriticalCollapse.ExtOwnerD

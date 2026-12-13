module

public import CriticalCollapse.Proofs.ExtOwnerB.Products
public import CriticalCollapse.Proofs.P51x289.Mix
public import CriticalCollapse.Proofs.Cm232.Commutation

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P52G-TL, analytic intermediate (P52-GAPS L111–117):
propagate an outgoing datum across a negative u interval using classical
within-interval derivatives. The coefficient is uniform in the endpoints. -/
theorem negative_transport_bound {u b q A E : ℝ} {f df : ℝ → ℝ}
    (hub : u ≤ b) (hb : b < 0) (hq : 1 ≤ q) (hA : 0 ≤ A)
    (hd : ∀ s ∈ Icc u b, HasDerivWithinAt f (df s) (Icc u b) s)
    (hdf : ∀ s ∈ Icc u b, |df s| ≤ A*|s|^(q-1))
    (hedge : |f b| ≤ E*|u|^q) : |f u| ≤ (E+A)*|u|^q := by
  have hu : u < 0 := hub.trans_lt hb
  have hx : 0 < |u| := abs_pos.mpr hu.ne
  have hder : ∀ s ∈ Icc u b, ‖df s‖ ≤ A*|u|^(q-1) := by
    intro s hs
    have hs0 : s < 0 := hs.2.trans_lt hb
    have habs : |s| ≤ |u| := by rw [abs_of_neg hs0,abs_of_neg hu]; linarith [hs.1]
    exact (hdf s hs).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg s) habs (by linarith)) hA)
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hder
    (convex_Icc u b) (show u ∈ Icc u b from ⟨le_rfl,hub⟩)
    (show b ∈ Icc u b from ⟨hub,le_rfl⟩)
  simp only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hub)] at hm
  have hlen : b-u ≤ |u| := by rw [abs_of_neg hu]; linarith
  have hm' := hm.trans (mul_le_mul_of_nonneg_left hlen (by positivity : 0 ≤ A*|u|^(q-1)))
  have hp : |u|^(q-1)*|u| = |u|^q := by
    rw [← Real.rpow_add_one hx.ne']
    congr 1
    ring
  have hm'' : |f b-f u| ≤ A*|u|^q := by
    calc
      _ ≤ A*|u|^(q-1)*|u| := hm'
      _ = _ := by rw [mul_assoc,hp]
  have ht := abs_add_le (f u-f b) (f b)
  rw [sub_add_cancel,abs_sub_comm] at ht
  nlinarith

/-- Graph node P52G-TL, analytic theorem (P52-GAPS L101–120): the
source P3 and Phi1/Phi2 weights, plus the outgoing top Taylor datum,
give the top log-lapse bound. The commuted source and its slice derivative
are proved from the frozen PDE, including at the top order. -/
theorem lapse_top_bound (k : ℕ) (C P E Λ : ℝ) (hC : 1 ≤ C)
    (hP : 0 ≤ P) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (a ε T w : ℝ) (Ω r φ : ℝ × ℝ → ℝ),
      0 < ε → a < -ε → 0 < T → 1 ≤ (k:ℝ)*w →
    let D := Icc a (-ε) ×ˢ Icc 0 T
    IsDoubleNullSolution k Λ D Ω r φ →
    (∀ p ∈ D, 0 < r p) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
      Ω (u,V) ≤ C*|u|^(w-1)) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
      |((partialV D)^[j] (fun p => Real.log (Ω p))) (u,V)| ≤ C*|u|^((j:ℝ)*w)) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV D)^[j] φ) (u,V)| ≤ P*|u|^((j:ℝ)*w)) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ j ≤ k-1,
      |partialU D ((partialV D)^[j] φ) (u,V)| ≤ P*|u|^((j:ℝ)*w-1)) →
    (∀ V ∈ Icc 0 T,
      |((partialV D)^[k] (fun p => Real.log (Ω p))) (-ε,V)| ≤ E*ε^((k:ℝ)*w)) →
    ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T,
      |((partialV D)^[k] (fun p => Real.log (Ω p))) (u,V)| ≤
        (|E|+K)*|u|^((k:ℝ)*w) := by
  obtain ⟨A,hA,hAj⟩ := Pa236.p52gPa_lapse_jets k C hC
  let K := (2:ℝ)^(k-1)*P*P+|Λ|/2*A
  refine ⟨K+1,by dsimp [K]; positivity,?_⟩
  intro a ε T w Ω r φ hε ha hT hkw
  dsimp only
  intro hs hr hΩ hl hΦ hU hEdge u hu V hV
  let D := Icc a (-ε) ×ˢ Icc 0 T
  let l := fun p => Real.log (Ω p)
  have hk := hs.1
  have hD := hs.2.1
  have hIn : (Icc a (-ε)).Nontrivial :=
    ⟨a,⟨le_rfl,ha.le⟩,-ε,⟨ha.le,le_rfl⟩,ha.ne⟩
  have hJn : (Icc (0:ℝ) T).Nontrivial :=
    ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  have hcl := Cm232.product_subset_closure_interior ordConnected_Icc ordConnected_Icc
    hIn hJn
  have hφk := hs.2.2.2.2.1
  have hφu : ContDiffOn ℝ (k-1:ℕ) (partialU D φ) D :=
    Calc.contDiffOn_partialU hD (hφk.of_le (by norm_cast; omega))
  have hφv : ContDiffOn ℝ (k-1:ℕ) (partialV D φ) D :=
    Calc.contDiffOn_partialV hD (hφk.of_le (by norm_cast; omega))
  have hΩk := hs.2.2.1
  have hΩn : ContDiffOn ℝ (k-1:ℕ) Ω D := hΩk.of_le (by norm_cast; omega)
  have hsource (s : ℝ) (hsu : s ∈ Icc a (-ε)) :
      |((partialV D)^[k-1] (Ode4.bn08LogSource Λ D Ω φ)) (s,V)| ≤
        K*|s|^((k:ℝ)*w-1) := by
    have hs0 : s < 0 := hsu.2.trans_lt (neg_neg_of_pos hε)
    have hx : 0 < |s| := abs_pos.mpr hs0.ne
    have hp : (s,V) ∈ D := ⟨hsu,hV⟩
    have hub (j : ℕ) (hj : j ≤ k-1) :
        |((partialV D)^[j] (partialU D φ)) (s,V)| ≤ P*|s|^((j:ℝ)*w+(-1)) := by
      rw [Calc.iterate_partialV_partialU_comm hD hcl j
        (hφk.of_le (by norm_cast; omega)) hp]
      simpa only [sub_eq_add_neg] using hU s hsu V hV j hj
    have hvb (j : ℕ) (hj : j ≤ k-1) :
        |((partialV D)^[j] (partialV D φ)) (s,V)| ≤ P*|s|^((j:ℝ)*w+w) := by
      simpa only [Function.iterate_succ_apply,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using
        hΦ s hsu V hV (j+1) (by omega) (by omega)
    have hprod := normal_product_bound ordConnected_Icc hJn
      hD hφu hφv hp hx hub hvb
    have he : EqOn (Ode4.bn08LogSource Λ D Ω φ)
        (fun p => -1*(partialU D φ p*partialV D φ p)+(Λ/2)*Ω p) D := by
      intro p _
      dsimp [Ode4.bn08LogSource]
      ring
    rw [Calc.iterate_partialV_congr (k-1) he hp,
      Bnc04b.auxiliaryNormal_add hD (k-1) (contDiffOn_const.mul (hφu.mul hφv))
        (contDiffOn_const.mul hΩn) (s,V) hp,
      Bnc04b.auxiliaryNormal_const_mul hD (k-1) (-1) (hφu.mul hφv) (s,V) hp,
      Bnc04b.auxiliaryNormal_const_mul hD (k-1) (Λ/2) hΩn (s,V) hp]
    have hexp : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hAj' := hAj D Ω hD hΩk hs.2.2.2.2.2.1 s T |s| w hT hx
      (fun t ht => ⟨hsu,ht⟩)
      (fun t ht => (hΩ s hsu t ht).trans (by gcongr; nlinarith))
      (fun j hj hjk t ht => (hl s hsu t ht j hj hjk).trans (by gcongr; linarith))
      (k-1) le_rfl V hV
    have hc : ((k-1:ℕ):ℝ) = (k:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
    have hpw : |s|^(w-1)*(|s|^w)^(k-1) = |s|^((k:ℝ)*w-1) := by
      rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_add hx,hc]
      congr 1
      ring
    rw [mul_assoc,hpw] at hAj'
    rw [hc,show ((k:ℝ)-1)*w+(-1)+w = (k:ℝ)*w-1 by ring] at hprod
    have hpot := mul_le_mul_of_nonneg_left hAj' (abs_nonneg (Λ/2))
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hpot
    have ht := abs_add_le
      (-1*((partialV D)^[k-1] (fun p => partialU D φ p*partialV D φ p)) (s,V))
      ((Λ/2)*((partialV D)^[k-1] Ω) (s,V))
    simp only [neg_mul,one_mul,abs_neg,abs_mul] at ht
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
    simp only [neg_mul,one_mul]
    dsimp only [K]
    nlinarith
  have hd := (P51x289.p51e3Mix ordConnected_Icc ordConnected_Icc
    hIn hJn hs hr).1 k (by omega) le_rfl
  have hub : u ≤ -ε := hu.2
  have hedge : |((partialV D)^[k] l) (-ε,V)| ≤ |E| * |u|^((k:ℝ)*w) := by
    apply (hEdge V hV).trans
    have hεu : ε ≤ |u| := by rw [abs_of_neg (hu.2.trans_lt (neg_neg_of_pos hε))]; linarith
    exact (mul_le_mul_of_nonneg_right (le_abs_self E) (Real.rpow_nonneg hε.le _)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε.le hεu (by linarith)) (abs_nonneg E))
  have hd' : ∀ s ∈ Icc u (-ε), HasDerivWithinAt
      (fun t => ((partialV D)^[k] l) (t,V))
      (((partialV D)^[k-1] (Ode4.bn08LogSource Λ D Ω φ)) (s,V)) (Icc u (-ε)) s := by
    intro s hsu
    exact ((hd (s,V) ⟨⟨hu.1.trans hsu.1,hsu.2⟩,hV⟩).2).mono
      (Icc_subset_Icc hu.1 le_rfl)
  have hh := negative_transport_bound (E := |E|) hub (neg_neg_of_pos hε) hkw
    (by dsimp [K]; positivity : 0 ≤ K)
    hd'
    (fun s hsu => hsource s ⟨hu.1.trans hsu.1,hsu.2⟩) hedge
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith : |E|+K ≤ |E|+(K+1))
    (Real.rpow_nonneg (abs_nonneg u) _))

end CriticalCollapse.ExtOwnerB

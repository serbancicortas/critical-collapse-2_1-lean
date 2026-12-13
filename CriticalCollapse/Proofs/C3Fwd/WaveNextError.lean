module

public import CriticalCollapse.Proofs.C3Fwd.HigherPureError
public import CriticalCollapse.Proofs.C3Fwd.JetErrorClosure
public import CriticalCollapse.Proofs.Cm232.Commutation

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set GtCt14 GtCore148 GGGou2

/-- Graph node P53G-CONV, non-affine pure/mixed closure
(P52-GAPS L263–266): once all forcing errors through order n are
known, common incoming traces and the known pure-V error give the
entire next field error. This supplies the logarithmic-lapse step. -/
theorem p53gConv_wave_next_error {n : ℕ} (hn : 1 ≤ n)
    {a b T C ρ : ℝ} (hab : a < b) (hT : 0 < T) (hT1 : T ≤ 1)
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    {f g H G : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (n+1:ℕ) f (Icc a b ×ˢ Icc 0 T))
    (hg : ContDiffOn ℝ (n+1:ℕ) g (Icc a b ×ˢ Icc 0 T))
    (hH : ContDiffOn ℝ n H (Icc a b ×ˢ Icc 0 T))
    (hG : ContDiffOn ℝ n G (Icc a b ×ˢ Icc 0 T))
    (he : EqOn (partialU (Icc a b ×ˢ Icc 0 T) (partialV (Icc a b ×ˢ Icc 0 T) f)) H
      (Icc a b ×ˢ Icc 0 T))
    (he₀ : EqOn (partialU (Icc a b ×ˢ Icc 0 T) (partialV (Icc a b ×ˢ Icc 0 T) g)) G
      (Icc a b ×ˢ Icc 0 T))
    (hedge : ∀ u ∈ Icc a b, f (u,0)=g (u,0))
    (hlo : JetDist n (Icc a b ×ˢ Icc 0 T) f g (C*ρ))
    (hforce : JetDist n (Icc a b ×ˢ Icc 0 T) H G (C*ρ))
    (hnormal : ∀ p ∈ Icc a b ×ˢ Icc 0 T,
      |((partialV (Icc a b ×ˢ Icc 0 T))^[n+1] f) p-
        ((partialV (Icc a b ×ˢ Icc 0 T))^[n+1] g) p| ≤ C*ρ) :
    JetDist (n+1) (Icc a b ×ˢ Icc 0 T) f g ((C+C*Real.exp C)*ρ) := by
  let D := Icc a b ×ˢ Icc 0 T
  let B := C+C*Real.exp C
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
  have hcl : D ⊆ closure (interior D) :=
    Cm232.product_subset_closure_interior ordConnected_Icc ordConnected_Icc
      ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
      ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  have hbase := p53gConv_mixed_difference_equation hD
    (hf.of_le (by exact_mod_cast (show 2 ≤ n+1 by omega)))
    (hg.of_le (by exact_mod_cast (show 2 ≤ n+1 by omega))) he he₀
  have hforceSub := jetDist_sub hD hH hG hforce
  have htop (p : ℝ × ℝ) (hp : p ∈ D) :
      |((partialU D)^[n] (fun q => H q-G q)) p| ≤ C*ρ := by
    have hh := gt22_words_of_jetDist (List.replicate n true) hforceSub
      (by simp) p hp
    simpa only [gt22_word_replicate,Loc4b.pd,ite_true] using hh
  have hpure := p53gConv_higher_pure_error hn hab hT hC hρ (hf.sub hg) (hH.sub hG) hbase
    (fun u hu => sub_eq_zero.mpr (hedge u hu)) (fun p hp =>
      (htop p hp).trans (by nlinarith [abs_nonneg (((partialU D)^[n+1] (fun q => f q-g q)) p)]))
  have hCB : C*ρ ≤ B*ρ := mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg hC (Real.exp_pos C).le)) hρ
  apply p53gConv_next_jet_error hD hcl hf hg (hlo.mono hCB)
  · intro w hw hu hv p hp
    have hr : ContDiffOn ℝ (n-1+2:ℕ) (fun q => f q-g q) D :=
      (hf.sub hg).of_le (by norm_cast; omega)
    have hh := p53gConv_mixed_word_bound hD hcl hr hbase
      (p53gConv_jet_order_le (Nat.sub_le n 1) hforceSub) w (by omega) hu hv hp
    rw [p53gConv_word_sub hD w (hf.of_le (by exact_mod_cast hw))
      (hg.of_le (by exact_mod_cast hw)) hp] at hh
    exact hh.trans hCB
  · intro p hp
    have hh := hpure p hp
    rw [p53gConv_u_sub hD (n+1) hf hg hp] at hh
    have hCT : C*T ≤ C := by nlinarith only [mul_le_mul_of_nonneg_left hT1 hC]
    have hcoef : C*T*Real.exp (C*T) ≤ B :=
      (mul_le_mul hCT (Real.exp_le_exp.mpr hCT) (Real.exp_pos _).le hC).trans
        (by dsimp [B]; linarith)
    exact ⟨hh.trans (mul_le_mul_of_nonneg_right hcoef hρ),(hnormal p hp).trans hCB⟩

/-- Graph node P53G-CONV, extra radius closure
(P52-GAPS L261–266): the mixed wave-forcing error and the two pure
Raychaudhuri errors give the next full radius order. No next-order
radius estimate is an input. -/
theorem p53gConv_radius_next_error {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    {n : ℕ} {f g H G : ℝ × ℝ → ℝ} {B : ℝ}
    (hf : ContDiffOn ℝ (n+2:ℕ) f D) (hg : ContDiffOn ℝ (n+2:ℕ) g D)
    (hH : ContDiffOn ℝ n H D) (hG : ContDiffOn ℝ n G D)
    (he : EqOn (partialU D (partialV D f)) H D)
    (he₀ : EqOn (partialU D (partialV D g)) G D)
    (hlo : JetDist (n+1) D f g B) (hforce : JetDist n D H G B)
    (hu : JetDist n D (partialU D (partialU D f)) (partialU D (partialU D g)) B)
    (hv : JetDist n D (partialV D (partialV D f)) (partialV D (partialV D g)) B) :
    JetDist (n+2) D f g B := by
  have hf1 : ContDiffOn ℝ (n+1+1:ℕ) f D := by simpa only [Nat.add_assoc] using hf
  have hg1 : ContDiffOn ℝ (n+1+1:ℕ) g D := by simpa only [Nat.add_assoc] using hg
  have hbase := p53gConv_mixed_difference_equation hD
    (hf.of_le (by exact_mod_cast (show 2 ≤ n+2 by omega)))
    (hg.of_le (by exact_mod_cast (show 2 ≤ n+2 by omega))) he he₀
  apply p53gConv_next_jet_error hD hcl hf1 hg1 hlo
  · intro w hw hwu hwv p hp
    have hh := p53gConv_mixed_word_bound hD hcl (hf.sub hg) hbase
      (jetDist_sub hD hH hG hforce) w hw hwu hwv hp
    rw [p53gConv_word_sub hD w (hf.of_le (by exact_mod_cast hw))
      (hg.of_le (by exact_mod_cast hw)) hp] at hh
    exact hh
  · intro p hp
    have hUUf : ContDiffOn ℝ n (partialU D (partialU D f)) D :=
      Calc.contDiffOn_partialU hD (Calc.contDiffOn_partialU hD hf1)
    have hUUg : ContDiffOn ℝ n (partialU D (partialU D g)) D :=
      Calc.contDiffOn_partialU hD (Calc.contDiffOn_partialU hD hg1)
    have hVVf : ContDiffOn ℝ n (partialV D (partialV D f)) D :=
      Calc.contDiffOn_partialV hD (Calc.contDiffOn_partialV hD hf1)
    have hVVg : ContDiffOn ℝ n (partialV D (partialV D g)) D :=
      Calc.contDiffOn_partialV hD (Calc.contDiffOn_partialV hD hg1)
    have hU := p53gConv_word_error_of_jetDist hD hUUf hUUg hu
      (List.replicate n true) (by simp) hp
    have hV := p53gConv_word_error_of_jetDist hD hVVf hVVg hv
      (List.replicate n false) (by simp) hp
    simp only [gt22_word_replicate,Loc4b.pd,ite_true,Bool.false_eq_true,ite_false] at hU hV
    have eqU (f : ℝ × ℝ → ℝ) :
        ((partialU D)^[n] (partialU D (partialU D f)))=((partialU D)^[n+2] f) := by
      rw [Function.iterate_add_apply]
      rfl
    have eqV (f : ℝ × ℝ → ℝ) :
        ((partialV D)^[n] (partialV D (partialV D f)))=((partialV D)^[n+2] f) := by
      rw [Function.iterate_add_apply]
      rfl
    rw [eqU f,eqU g] at hU
    rw [eqV f,eqV g] at hV
    exact ⟨hU,hV⟩

end CriticalCollapse.C3Fwd

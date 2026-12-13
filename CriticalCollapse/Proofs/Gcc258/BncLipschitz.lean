module

public import CriticalCollapse.Proofs.Gcc258.BncEstimates
public import CriticalCollapse.Proofs.Gcc258.BncCalculus

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set Loc4 Loc4b GtCt14 SmallSet2.Unique Bnc238 Bnc255

/-- Graph node BNC09-01S(b): every
top-order jet is Lipschitz on every closed horizontal slice of its centre
triangle, including one-sided endpoints and the apex. This uses the proved
time derivative and commutation, with no differentiability assumption on
the jets beyond the source C³ datum. -/
theorem bnc0901S_localLipschitz {Λ M t₀ δ : ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    (hδ14 : δ ≤ delta14' M) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hMF : 4*(1+|Λ|+fC2Norm t₀ δ F^2) ≤ M)
    {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ)
    {ρ t s : ℝ} (ht : (ρ,t) ∈ deltaJ t₀ δ) (hs : (ρ,s) ∈ deltaJ t₀ δ) :
    (∀ a b c : Bool,
      |pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b (pd (deltaJ t₀ δ) c X.1)) (ρ,s)-
        pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b (pd (deltaJ t₀ δ) c X.1)) (ρ,t)| ≤
        bnc0900DerivativeConstant M*fC3Norm t₀ δ F*|s-t|) ∧
    (∀ a b : Bool,
      |pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b X.2.1) (ρ,s)-
        pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b X.2.1) (ρ,t)| ≤
        bnc0900DerivativeConstant M*fC3Norm t₀ δ F*|s-t|) ∧
    (∀ a b : Bool,
      |pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b X.2.2) (ρ,s)-
        pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b X.2.2) (ρ,t)| ≤
        bnc0900DerivativeConstant M*fC3Norm t₀ δ F*|s-t|) := by
  obtain ⟨cf,cw,cr,hft,hmt⟩ := bnc0901S_timeJets hΛ hδ hδ14 hF hMF hX
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hcl := subset_closure_interior_deltaJ t₀ hδ
  refine ⟨?_,?_,?_⟩
  · intro a b c
    apply bnc0901S_horizontal hδ (contDiffOn_pd hu a (contDiffOn_pd hu b (contDiffOn_pd hu c cr))) ht hs
    intro p hp
    rw [bnc0901S_time_pd3 hu hcl cr a b c hp]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hmt p hp a b c)
  · intro a b
    apply bnc0901S_horizontal hδ (contDiffOn_pd hu a (contDiffOn_pd hu b cw)) ht hs
    intro p hp
    rw [bnc0901S_time_pd2 hu hcl cw a b hp]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hmt p hp a b true)
  · intro a b
    apply bnc0901S_horizontal hδ (contDiffOn_pd hu a (contDiffOn_pd hu b cf)) ht hs
    intro p hp
    rw [bnc0901S_time_pd2 hu hcl cf a b hp]
    exact hft p hp a b

/-- Graph node BNC09-01S(b), chaining: a
uniform short-step Lipschitz bound on a closed interval gives the same bound
across any number of centre triangles. The subdivision is proved, rather
than assumed as a global Lipschitz premise. -/
theorem bnc0901S_chaining {f : ℝ → ℝ} {lo hi h K : ℝ}
    (hh : 0 < h)
    (hlocal : ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, |y-x| ≤ h → |f y-f x| ≤ K*|y-x|) :
    ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, |f y-f x| ≤ K*|y-x| := by
  suffices H : ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, x ≤ y → |f y-f x| ≤ K*(y-x) by
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · simpa only [abs_of_nonneg (sub_nonneg.mpr hxy)] using H x hx y hy hxy
    · simpa only [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hyx)] using H y hy x hx hyx
  intro x hx y hy hxy
  obtain ⟨n,hn⟩ := exists_nat_gt ((y-x)/h)
  have hn0 : 0 < n := by
    have : 0 ≤ (y-x)/h := div_nonneg (sub_nonneg.mpr hxy) hh.le
    have : (0 : ℝ) < n := this.trans_lt hn
    exact_mod_cast this
  let N : ℝ := n
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast hn0
  let step := (y-x)/N
  have hs : 0 ≤ step := div_nonneg (sub_nonneg.mpr hxy) hN.le
  have hsh : step ≤ h := by
    apply (div_le_iff₀ hN).2
    have H := (div_lt_iff₀ hh).mp hn
    dsimp only [N]
    linarith
  have hstep : ∀ j : ℕ, j ≤ n → x+j*step ∈ Icc lo hi := by
    intro j hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hjN : (j : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hj
    have hh' : N*step = y-x := by dsimp [step]; field_simp
    constructor
    · nlinarith [hx.1]
    · nlinarith [hy.2]
  have H : ∀ j : ℕ, j ≤ n → |f (x+j*step)-f x| ≤ K*(j*step) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hi := ih (by omega)
      have hL := hlocal (x+j*step) (hstep j (by omega))
        (x+(j+1)*step) (by simpa only [Nat.cast_add,Nat.cast_one] using hstep (j+1) hj) (by
          rw [show x+(j+1)*step-(x+j*step) = step by ring,abs_of_nonneg hs]
          exact hsh)
      have he : x+(j+1)*step-(x+j*step) = step := by ring
      rw [he,abs_of_nonneg hs] at hL
      have H := abs_add_le (f (x+(j+1)*step)-f (x+j*step)) (f (x+j*step)-f x)
      simp only [sub_add_sub_cancel] at H
      push_cast
      nlinarith
  have he : x+n*step = y := by dsimp [step,N]; field_simp; ring
  have Hn := H n le_rfl
  rw [he] at Hn
  have he' : (n : ℝ)*step = y-x := by linarith
  simpa only [he'] using Hn

end CriticalCollapse.Gcc258

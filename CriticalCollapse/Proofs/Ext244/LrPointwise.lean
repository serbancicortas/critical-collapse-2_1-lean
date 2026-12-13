module

public import CriticalCollapse.Proofs.Ext244.LogJets
public import CriticalCollapse.Proofs.Ext244.QuotientJets
public import CriticalCollapse.Proofs.Ext244.Slices

/- Reused from the partial analytic development, with source references and
within-domain conventions retained. -/

@[expose] public section
namespace CriticalCollapse.Ext244
open Set

/-- P52G-LR, an intermediate for P52G-FB (P52-GAPS L79–88):
the full normal and mixed logarithmic bounds follow from the radius and
mixed-radius scales and relative differences. The domains need not be
rectangles: only nontrivial vertical source slices are used. This helper
keeps the analytic inputs explicit for discharge by PA and A1. -/
theorem p52gLr_pointwise_of_radius_bounds (k : ℕ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (B D : Set (ℝ × ℝ)) (r ra : ℝ × ℝ → ℝ),
      UniqueDiffOn ℝ B → UniqueDiffOn ℝ D →
      B ⊆ closure (interior B) → D ⊆ closure (interior D) →
      ContDiffOn ℝ (k+1:ℕ) r B → ContDiffOn ℝ (k+1:ℕ) ra D →
      (∀ p ∈ B, 0 < r p) → (∀ p ∈ D, 0 < ra p) →
      ∀ (J H : Set ℝ), UniqueDiffOn ℝ J → UniqueDiffOn ℝ H →
      ∀ (u V x t ρ : ℝ), V ∈ J → (0:ℝ) ∈ H → 0 < x → 0 < t → 0 ≤ ρ →
      (∀ v ∈ J, (u,v) ∈ D) → (∀ v ∈ H, (u,v) ∈ B) →
      x/4 ≤ ra (u,V) → x/4 ≤ r (u,0) →
      (∀ j ≤ k, |((partialV D)^[j] ra) (u,V)| ≤ C*x*t^j) →
      (∀ j ≤ k, |((partialV B)^[j] r) (u,0)| ≤ C*x*t^j) →
      (∀ j ≤ k, |((partialV D)^[j] ra) (u,V)-((partialV B)^[j] r) (u,0)| ≤ C*ρ*x*t^j) →
      (∀ j ≤ k-1, |partialU D ((partialV D)^[j] ra) (u,V)| ≤ C*t^j) →
      (∀ j ≤ k-1, |partialU B ((partialV B)^[j] r) (u,0)| ≤ C*t^j) →
      (∀ j ≤ k-1, |partialU D ((partialV D)^[j] ra) (u,V)-
        partialU B ((partialV B)^[j] r) (u,0)| ≤ C*ρ*t^j) →
      (∀ m : ℕ, 1 ≤ m → m ≤ k →
        |((partialV D)^[m] (fun p => Real.log (ra p))) (u,V)| ≤ K*t^m ∧
        |((partialV B)^[m] (fun p => Real.log (r p))) (u,0)| ≤ K*t^m ∧
        |((partialV D)^[m] (fun p => Real.log (ra p))) (u,V)-
          ((partialV B)^[m] (fun p => Real.log (r p))) (u,0)| ≤ K*ρ*t^m) ∧
      (∀ j ≤ k-1,
        |partialU D ((partialV D)^[j] (fun p => Real.log (ra p))) (u,V)| ≤ (K/x)*t^j ∧
        |partialU B ((partialV B)^[j] (fun p => Real.log (r p))) (u,0)| ≤ (K/x)*t^j ∧
        |partialU D ((partialV D)^[j] (fun p => Real.log (ra p))) (u,V)-
          partialU B ((partialV B)^[j] (fun p => Real.log (r p))) (u,0)| ≤ (K/x)*ρ*t^j) := by
  obtain ⟨A,hA,hnormal⟩ := p52gLr_log_weighted k C hC
  obtain ⟨E,hE,hmixed⟩ := p52gLr_quotient_weighted (k-1) C hC
  let K := max A E
  have hAK : A ≤ K := le_max_left _ _
  have hEK : E ≤ K := le_max_right _ _
  refine ⟨K,hA.trans_le hAK,?_⟩
  intro B D r ra hB hD hBc hDc hr hra hrpos hrapos J H hJ hH u V x t ρ hV h0 hx ht hρ
    htraceD htraceB hrlo hrblo hfb hgb hdiff hY hZ hdYZ
  let f := fun v => ra (u,v)
  let g := fun v => r (u,v)
  let y := fun v => partialU D ra (u,v)
  let z := fun v => partialU B r (u,v)
  have hf : ContDiffOn ℝ k f J :=
    (hra.of_le (by exact_mod_cast (Nat.le_succ k))).comp (contDiffOn_const.prodMk contDiffOn_id) htraceD
  have hg : ContDiffOn ℝ k g H :=
    (hr.of_le (by exact_mod_cast (Nat.le_succ k))).comp (contDiffOn_const.prodMk contDiffOn_id) htraceB
  have hy : ContDiffOn ℝ (k-1:ℕ) y J :=
    ((Calc.contDiffOn_partialU hD hra).of_le (by exact_mod_cast Nat.sub_le k 1)).comp
      (contDiffOn_const.prodMk contDiffOn_id) htraceD
  have hz : ContDiffOn ℝ (k-1:ℕ) z H :=
    ((Calc.contDiffOn_partialU hB hr).of_le (by exact_mod_cast Nat.sub_le k 1)).comp
      (contDiffOn_const.prodMk contDiffOn_id) htraceB
  have hfn : ∀ v ∈ J, f v ≠ 0 := fun v hv => (hrapos (u,v) (htraceD v hv)).ne'
  have hgn : ∀ v ∈ H, g v ≠ 0 := fun v hv => (hrpos (u,v) (htraceB v hv)).ne'
  have hfj (j : ℕ) (hj : j ≤ k) : iteratedDerivWithin j f J V = ((partialV D)^[j] ra) (u,V) :=
    (Bt233.iterate_partialV_trace hJ hD htraceD j
      (hra.of_le (by exact_mod_cast (hj.trans (Nat.le_succ k)))) V hV).symm
  have hgj (j : ℕ) (hj : j ≤ k) : iteratedDerivWithin j g H 0 = ((partialV B)^[j] r) (u,0) :=
    (Bt233.iterate_partialV_trace hH hB htraceB j
      (hr.of_le (by exact_mod_cast (hj.trans (Nat.le_succ k)))) 0 h0).symm
  have hnormal' := hnormal J H hJ hH f g hf hg hfn hgn V 0 x t ρ hV h0 hx ht hρ hrlo hrblo
    (fun j hj => by rw [hfj j hj]; exact hfb j hj)
    (fun j hj => by rw [hgj j hj]; exact hgb j hj)
    (fun j hj => by rw [hfj j hj,hgj j hj]; exact hdiff j hj)
  have hyj (j : ℕ) (hj : j ≤ k-1) : iteratedDerivWithin j y J V =
      partialU D ((partialV D)^[j] ra) (u,V) :=
    p52gLr_mixed_radius_slice hD hDc hra hJ htraceD hV (hj.trans (Nat.sub_le _ _))
  have hzj (j : ℕ) (hj : j ≤ k-1) : iteratedDerivWithin j z H 0 =
      partialU B ((partialV B)^[j] r) (u,0) :=
    p52gLr_mixed_radius_slice hB hBc hr hH htraceB h0 (hj.trans (Nat.sub_le _ _))
  have hmixed' := hmixed J H hJ hH f g y z
    (hf.of_le (by exact_mod_cast Nat.sub_le k 1))
    (hg.of_le (by exact_mod_cast Nat.sub_le k 1)) hy hz hfn hgn
    V 0 x t ρ hV h0 hx ht hρ hrlo hrblo
    (fun j hj => by rw [hfj j (hj.trans (Nat.sub_le _ _))]; exact hfb j (hj.trans (Nat.sub_le _ _)))
    (fun j hj => by rw [hgj j (hj.trans (Nat.sub_le _ _))]; exact hgb j (hj.trans (Nat.sub_le _ _)))
    (fun j hj => by
      rw [hfj j (hj.trans (Nat.sub_le _ _)),hgj j (hj.trans (Nat.sub_le _ _))]
      exact hdiff j (hj.trans (Nat.sub_le _ _)))
    (fun j hj => by rw [hyj j hj]; exact hY j hj)
    (fun j hj => by rw [hzj j hj]; exact hZ j hj)
    (fun j hj => by rw [hyj j hj,hzj j hj]; exact hdYZ j hj)
  have hlogD : ContDiffOn ℝ (k+1:ℕ) (fun p => Real.log (ra p)) D :=
    hra.log (fun p hp => (hrapos p hp).ne')
  have hlogB : ContDiffOn ℝ (k+1:ℕ) (fun p => Real.log (r p)) B :=
    hr.log (fun p hp => (hrpos p hp).ne')
  constructor
  · intro m hm hmk
    rw [Bt233.iterate_partialV_trace hJ hD htraceD m
      (hlogD.of_le (by exact_mod_cast (hmk.trans (Nat.le_succ k)))) V hV,
      Bt233.iterate_partialV_trace hH hB htraceB m
        (hlogB.of_le (by exact_mod_cast (hmk.trans (Nat.le_succ k)))) 0 h0]
    obtain ⟨ha,hb,hd⟩ := hnormal' m hm hmk
    exact ⟨ha.trans (by gcongr),hb.trans (by gcongr),hd.trans (by gcongr)⟩
  · intro j hj
    rw [p52gLr_mixed_log_slice hD hDc hra hrapos hJ htraceD hV (hj.trans (Nat.sub_le _ _)),
      p52gLr_mixed_log_slice hB hBc hr hrpos hH htraceB h0 (hj.trans (Nat.sub_le _ _))]
    obtain ⟨ha,hb,hd⟩ := hmixed' j hj
    exact ⟨ha.trans (by gcongr),hb.trans (by gcongr),hd.trans (by gcongr)⟩

end CriticalCollapse.Ext244

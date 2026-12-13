module

public import CriticalCollapse.Proofs.Remainder.TransportCalculus
public import CriticalCollapse.Proofs.Bt233.Edges

@[expose] public section
namespace CriticalCollapse.Remainder
open Set DoubleNull

/-- R1F-INIT (REGION-I-FOURTH L303): all four native product
jets equal the one-dimensional within-slice jets on a closed
off-centre interval, including the matching-curve endpoint. -/
theorem product_slice_jets {D : Set (ℝ × ℝ)} {J : Set ℝ}
    (hD : UniqueDiffOn ℝ D) (hJ : UniqueDiffOn ℝ J)
    {r φ : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r D) (hf : ContDiffOn ℝ 4 φ D)
    (hpos : ∀ p ∈ D, p.1 < p.2 → 0 < r p)
    {u : ℝ} (hmap : ∀ v ∈ J, (u,v) ∈ D) (hoff : ∀ v ∈ J, u < v) :
    ContDiffOn ℝ 3 (fun v => Real.sqrt (r (u,v))*derivWithin (fun t => φ (u,t)) J v) J ∧
    ∀ k ≤ 3, ∀ x ∈ J,
      ((partialV D)^[k] (fun p => Real.sqrt (r p)*partialV D φ p)) (u,x) =
      iteratedDerivWithin k
        (fun v => Real.sqrt (r (u,v))*derivWithin (fun t => φ (u,t)) J v) J x := by
  have hrs := hr.comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  have hfs := hf.comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  have hg := (hrs.sqrt (fun v hv => (hpos (u,v) (hmap v hv) (hoff v hv)).ne')).mul
    (hfs.derivWithin hJ (by norm_num))
  refine ⟨hg,?_⟩
  let O := {p : ℝ × ℝ | p.1 < p.2}
  let E := D ∩ O
  have hO : IsOpen O := isOpen_lt continuous_fst continuous_snd
  have hE : UniqueDiffOn ℝ E := hD.inter hO
  have hmapE : ∀ v ∈ J, (u,v) ∈ E := fun v hv => ⟨hmap v hv,hoff v hv⟩
  let F := fun p => Real.sqrt (r p)*partialV D φ p
  have hF : ContDiffOn ℝ 3 F E :=
    ((hr.mono inter_subset_left).sqrt (fun p hp => (hpos p hp.1 hp.2).ne')).mul
      ((Calc.contDiffOn_partialV hD hf).mono inter_subset_left)
  intro k hk x hx
  have H := Bt233.iterate_partialV_trace hJ hE hmapE k
    (hF.of_le (by exact_mod_cast hk)) x hx
  rw [Ria279.iteratedV_inter_open6 hO F k (hmapE x hx)] at H
  refine H.trans (iteratedDerivWithin_congr ?_ hx)
  intro v hv
  have hV := Bt233.iterate_partialV_trace hJ hD hmap 1 (hf.of_le (by norm_num)) v hv
  simpa only [F,Function.iterate_one,iteratedDerivWithin_one] using
    congrArg (fun z => Real.sqrt (r (u,v))*z) hV

end CriticalCollapse.Remainder

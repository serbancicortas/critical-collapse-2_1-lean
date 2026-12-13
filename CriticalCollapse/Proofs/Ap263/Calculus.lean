module

public import CriticalCollapse.Proofs.Ap263.Basic
public import CriticalCollapse.Proofs.Ap263.Rays

@[expose] public section
namespace CriticalCollapse.Ap263
open Set DoubleNull Geom Geom2

/-- Graph node GT-CONT-AP: the three FTC ray estimates
for a C2 field on the source domain. Endpoint bounds are on the closure of Z;
majorants for mixed derivatives are needed only on S minus Z. -/
theorem rayBounds {D S Z : Set (ℝ × ℝ)} {f G H : ℝ × ℝ → ℝ} {CZ : ℝ}
    (hSD : S ⊆ D) (hD : UniqueDiffOn ℝ D) (hacc : D ⊆ closure (interior D))
    (hf : ContDiffOn ℝ 2 f D) (hG : ContinuousOn G S) (hH : ContinuousOn H S)
    (hmix : ∀ p ∈ S \ Z, |partialU D (partialV D f) p| ≤ G p)
    (hfirst : ∀ p ∈ S \ Z, |partialV D f p| ≤ H p)
    (hCZ : ∀ p ∈ S ∩ closure Z, |f p| + |partialU D f p| + |partialV D f p| ≤ CZ)
    {q : ℝ × ℝ} (hu : q.1 ≤ uZ Z q) (hv : xiZ Z q ≤ q.2)
    (heu : (uZ Z q,q.2) ∈ S ∩ closure Z) (hev : (q.1,xiZ Z q) ∈ S ∩ closure Z)
    (hru : ∀ t ∈ Icc q.1 (uZ Z q), (t,q.2) ∈ S)
    (hrv : ∀ t ∈ Icc (xiZ Z q) q.2, (q.1,t) ∈ S)
    (hnu : ∀ t ∈ Ioo q.1 (uZ Z q), (t,q.2) ∉ Z)
    (hnv : ∀ t ∈ Ioo (xiZ Z q) q.2, (q.1,t) ∉ Z) :
    (|f q| ≤ CZ + ∫ t in xiZ Z q..q.2, H (q.1,t)) ∧
    (|partialU D f q| ≤ CZ + ∫ t in xiZ Z q..q.2, G (q.1,t)) ∧
    (|partialV D f q| ≤ CZ + ∫ t in q.1..uZ Z q, G (t,q.2)) := by
  have hu1 : ContDiffOn ℝ 1 (partialU D f) D := contDiffOn_partialU (n := 1) hf hD
  have hv1 : ContDiffOn ℝ 1 (partialV D f) D := contDiffOn_partialV (n := 1) hf hD
  have hm0 : ContinuousOn (partialU D (partialV D f)) D :=
    (contDiffOn_partialU (n := 0) hv1 hD).continuousOn
  have cu : ContinuousOn (fun t => G (t,q.2)) (Icc q.1 (uZ Z q)) :=
    hG.comp (by fun_prop) hru
  have cv : ContinuousOn (fun t => G (q.1,t)) (Icc (xiZ Z q) q.2) :=
    hG.comp (by fun_prop) hrv
  have ch : ContinuousOn (fun t => H (q.1,t)) (Icc (xiZ Z q) q.2) :=
    hH.comp (by fun_prop) hrv
  have hd0 : ∀ t ∈ Icc (xiZ Z q) q.2,
      HasDerivWithinAt (fun t => f (q.1,t)) (partialV D f (q.1,t))
        (Icc (xiZ Z q) q.2) t := by
    intro t ht
    exact sliceV (hf.differentiableOn (by norm_num) _ (hSD (hrv t ht)))
      (fun t ht => hSD (hrv t ht))
  have hd1 : ∀ t ∈ Icc (xiZ Z q) q.2,
      HasDerivWithinAt (fun t => partialU D f (q.1,t))
        (partialU D (partialV D f) (q.1,t)) (Icc (xiZ Z q) q.2) t := by
    intro t ht
    have hp := hSD (hrv t ht)
    rw [partialU_partialV_comm hf hD hp (hacc hp)]
    exact sliceV (hu1.differentiableOn (by norm_num) _ hp)
      (fun t ht => hSD (hrv t ht))
  have hd2 : ∀ t ∈ Icc q.1 (uZ Z q),
      HasDerivWithinAt (fun t => partialV D f (t,q.2))
        (partialU D (partialV D f) (t,q.2)) (Icc q.1 (uZ Z q)) t := by
    intro t ht
    exact sliceU (hv1.differentiableOn (by norm_num) _ (hSD (hru t ht)))
      (fun t ht => hSD (hru t ht))
  have e0 := abs_sub_le_integral hv hd0
    (hv1.continuousOn.comp (by fun_prop) (fun t ht => hSD (hrv t ht))) ch
    (fun t ht => hfirst _ ⟨hrv t (Ioo_subset_Icc_self ht),hnv t ht⟩)
  have e1 := abs_sub_le_integral hv hd1
    (hm0.comp (by fun_prop) (fun t ht => hSD (hrv t ht))) cv
    (fun t ht => hmix _ ⟨hrv t (Ioo_subset_Icc_self ht),hnv t ht⟩)
  have e2 := abs_sub_le_integral hu hd2
    (hm0.comp (by fun_prop) (fun t ht => hSD (hru t ht))) cu
    (fun t ht => hmix _ ⟨hru t (Ioo_subset_Icc_self ht),hnu t ht⟩)
  have ezv := hCZ _ hev
  have ezu := hCZ _ heu
  have b0 : |f (q.1,xiZ Z q)| ≤ CZ := by
    linarith [abs_nonneg (partialU D f (q.1,xiZ Z q)), abs_nonneg (partialV D f (q.1,xiZ Z q))]
  have b1 : |partialU D f (q.1,xiZ Z q)| ≤ CZ := by
    linarith [abs_nonneg (f (q.1,xiZ Z q)), abs_nonneg (partialV D f (q.1,xiZ Z q))]
  have b2 : |partialV D f (uZ Z q,q.2)| ≤ CZ := by
    linarith [abs_nonneg (f (uZ Z q,q.2)), abs_nonneg (partialU D f (uZ Z q,q.2))]
  have triangle (a b : ℝ) : |a| ≤ |a-b| + |b| := by simpa using abs_sub_le a b 0
  refine ⟨?_,?_,?_⟩
  · have := triangle (f q) (f (q.1,xiZ Z q))
    simpa only [Prod.mk.eta,add_comm] using (this.trans (add_le_add e0 b0))
  · have := triangle (partialU D f q) (partialU D f (q.1,xiZ Z q))
    have hh := this.trans (add_le_add e1 b1)
    simpa only [Prod.mk.eta, add_comm] using hh
  · rw [abs_sub_comm] at e2
    have := triangle (partialV D f q) (partialV D f (uZ Z q,q.2))
    have hh := this.trans (add_le_add e2 b2)
    simpa only [Prod.mk.eta, add_comm] using hh

end CriticalCollapse.Ap263

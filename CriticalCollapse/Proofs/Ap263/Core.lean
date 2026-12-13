module

public import CriticalCollapse.Proofs.Ap263.Radius
public import CriticalCollapse.Proofs.Ap263.Scalar

@[expose] public section
namespace CriticalCollapse.Ap263
open Set DoubleNull Geom Geom2

/-- Graph node GT-CONT-AP: the source C1 sum controls
separately the C1 sums for radius, scalar and logarithmic lapse. -/
theorem firstOrderSize_components {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} {CZ : ℝ} (h : firstOrderSize D Ω r φ p ≤ CZ) :
    (|r p| + |partialU D r p| + |partialV D r p| ≤ CZ) ∧
    (|φ p| + |partialU D φ p| + |partialV D φ p| ≤ CZ) ∧
    (|Real.log (Ω p)| + |partialU D (fun q => Real.log (Ω q)) p| +
      |partialV D (fun q => Real.log (Ω q)) p| ≤ CZ) := by
  unfold firstOrderSize at h
  have h1 := abs_nonneg (r p)
  have h2 := abs_nonneg (Real.log (Ω p))
  have h3 := abs_nonneg (φ p)
  have h4 := abs_nonneg (partialU D r p)
  have h5 := abs_nonneg (partialU D (fun q => Real.log (Ω q)) p)
  have h6 := abs_nonneg (partialU D φ p)
  have h7 := abs_nonneg (partialV D r p)
  have h8 := abs_nonneg (partialV D (fun q => Real.log (Ω q)) p)
  have h9 := abs_nonneg (partialV D φ p)
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Graph node GT-CONT-AP: analytic core on a
backward-past set with the stopped-ray geometry of GT-CONT-BP. The hypotheses
here describe that geometry explicitly; the two public domain forms below
derive it from their source contracts. No field bound is assumed beyond
the source radius/lapse bound off Z and the C1 bound on the known region. -/
theorem apriori_core {k : ℕ} {Λ r₀ M CZ Δ Ubar Xi : ℝ}
    {D K S Z : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution k Λ D Ω r φ) (hSD : S ⊆ D)
    (hacc : D ⊆ closure (interior D)) (hK : IsCompact K) (hS : IsBPast K S) (hZS : Z ⊆ S)
    (hT0 : ∀ q ∈ K, q.1 ≤ Ubar ∧ Xi ≤ q.2)
    (hTΔ : ∀ q ∈ K, tG2 Ubar Xi q ≤ Δ)
    (hΔ : 0 ≤ Δ) (hr₀ : 0 < r₀) (hM0 : 0 ≤ M) (hCZ0 : 0 < CZ)
    (hr : ∀ p ∈ S \ Z, r₀ ≤ r p) (hM : ∀ p ∈ S \ Z, Ω p ≤ M)
    (hCZ : ∀ p ∈ S ∩ closure Z, firstOrderSize D Ω r φ p ≤ CZ)
    (hrays : ∀ q ∈ S,
      q.1 ≤ uZ Z q ∧ xiZ Z q ≤ q.2 ∧
      uZ Z q - q.1 ≤ Δ ∧ q.2 - xiZ Z q ≤ Δ ∧
      (uZ Z q,q.2) ∈ S ∩ closure Z ∧ (q.1,xiZ Z q) ∈ S ∩ closure Z ∧
      (∀ t ∈ Icc q.1 (uZ Z q), (t,q.2) ∈ S) ∧
      (∀ t ∈ Icc (xiZ Z q) q.2, (q.1,t) ∈ S) ∧
      (∀ t ∈ Ioo q.1 (uZ Z q), (t,q.2) ∉ Z) ∧
      (∀ t ∈ Ioo (xiZ Z q) q.2, (q.1,t) ∉ Z)) :
    ∀ p ∈ S, firstOrderSize D Ω r φ p ≤ firstOrderBound Λ r₀ M CZ Δ := by
  have hk := hs.1
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le
    (by exact_mod_cast (by omega : 2 ≤ k+1))
  have hf2 : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1.of_le (by exact_mod_cast hs.1)
  have hw2 : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    (hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).of_le (by exact_mod_cast hs.1)
  have hcR := ((hr2.continuousOn.abs.add
    (contDiffOn_partialU (n := 1) hr2 hs.2.1).continuousOn.abs).add
    (contDiffOn_partialV (n := 1) hr2 hs.2.1).continuousOn.abs).mono hSD
  have hcF := ((contDiffOn_partialU (n := 1) hf2 hs.2.1).continuousOn.abs.add
    (contDiffOn_partialV (n := 1) hf2 hs.2.1).continuousOn.abs).mono hSD
  have rayU : ∀ q ∈ S \ Z, q.1 ≤ uZ Z q ∧
      ∀ u, q.1 ≤ u → u ≤ uZ Z q → (u,q.2) ∈ S := by
    intro q hq
    have H := hrays q hq.1
    exact ⟨H.1,fun u hu hv => H.2.2.2.2.2.2.1 u ⟨hu,hv⟩⟩
  have rayV : ∀ q ∈ S \ Z, xiZ Z q ≤ q.2 ∧
      ∀ v, xiZ Z q ≤ v → v ≤ q.2 → (q.1,v) ∈ S := by
    intro q hq
    have H := hrays q hq.1
    exact ⟨H.2.1,fun v hu hv => H.2.2.2.2.2.2.2.1 v ⟨hu,hv⟩⟩
  have rZ : ∀ p ∈ S ∩ closure Z, |r p| + |partialU D r p| + |partialV D r p| ≤ CZ :=
    fun p hp => (firstOrderSize_components (hCZ p hp)).1
  have fZ : ∀ p ∈ S ∩ closure Z, |φ p| + |partialU D φ p| + |partialV D φ p| ≤ CZ :=
    fun p hp => (firstOrderSize_components (hCZ p hp)).2.1
  have wZ : ∀ p ∈ S ∩ closure Z,
      |Real.log (Ω p)| + |partialU D (fun q => Real.log (Ω q)) p| +
      |partialV D (fun q => Real.log (Ω q)) p| ≤ CZ :=
    fun p hp => (firstOrderSize_components (hCZ p hp)).2.2
  have hrint : ∀ q ∈ S \ Z,
      (|r q| + |partialU D r q| + |partialV D r q|) ≤ 3 * CZ +
        (1+|Λ| *M/2) * (∫ t in q.1..uZ Z q, |r (t,q.2)| + |partialU D r (t,q.2)| + |partialV D r (t,q.2)|) +
        (1+|Λ| *M/2) * ∫ t in xiZ Z q..q.2, |r (q.1,t)| + |partialU D r (q.1,t)| + |partialV D r (q.1,t)| := by
    intro q hq
    obtain ⟨hu,hv,_,_,eu,ev,ru,rv,nu,nv⟩ := hrays q hq.1
    exact radiusIntegral hs hSD hacc hM0 hM rZ hu hv eu ev ru rv nu nv
  have rbound : ∀ p ∈ S, |r p| + |partialU D r p| + |partialV D r p| ≤ radiusBound Λ M CZ Δ := by
    have H := gronwall2D_bPast_core hK hS hT0 hTΔ rayU rayV hcR
      (show 0 ≤ 3*CZ by positivity) (show 0 < 1+|Λ| *M/2 by positivity)
      (fun p hp => (rZ p ⟨hZS hp,subset_closure hp⟩).trans (by linarith)) hrint
    simpa only [Pi.add_apply,radiusBound,show 2*(3*CZ) = 6*CZ by ring] using H
  have rder : ∀ p ∈ S, |partialU D r p| + |partialV D r p| ≤ radiusBound Λ M CZ Δ := by
    intro p hp
    have := rbound p hp
    linarith [abs_nonneg (r p)]
  have hCr : 0 < radiusBound Λ M CZ Δ := by unfold radiusBound; positivity
  have hfint : ∀ q ∈ S \ Z,
      (|partialU D φ q| + |partialV D φ q|) ≤ 2 * CZ +
        (radiusBound Λ M CZ Δ / (2*r₀)) * (∫ t in q.1..uZ Z q, |partialU D φ (t,q.2)| + |partialV D φ (t,q.2)|) +
        (radiusBound Λ M CZ Δ / (2*r₀)) * ∫ t in xiZ Z q..q.2, |partialU D φ (q.1,t)| + |partialV D φ (q.1,t)| := by
    intro q hq
    obtain ⟨hu,hv,_,_,eu,ev,ru,rv,nu,nv⟩ := hrays q hq.1
    exact scalarIntegral hs hSD hacc hr₀ hr rder fZ hu hv eu ev ru rv nu nv
  have fbound : ∀ p ∈ S, |partialU D φ p| + |partialV D φ p| ≤ scalarBound Λ r₀ M CZ Δ := by
    have H := gronwall2D_bPast_core hK hS hT0 hTΔ rayU rayV hcF
      (show 0 ≤ 2*CZ by positivity) (show 0 < radiusBound Λ M CZ Δ / (2*r₀) by positivity)
      (fun p hp => (show |partialU D φ p| + |partialV D φ p| ≤ 2*CZ by
        have hh := fZ p ⟨hZS hp,subset_closure hp⟩
        linarith [abs_nonneg (φ p)])) hfint
    simpa only [Pi.add_apply,scalarBound,show 2*(2*CZ) = 4*CZ by ring] using H
  have hCf : 0 ≤ scalarBound Λ r₀ M CZ Δ := by unfold scalarBound; positivity
  have fvalue : ∀ p ∈ S, |φ p| ≤ CZ + Δ * scalarBound Λ r₀ M CZ Δ := by
    intro p hp
    obtain ⟨_,hv,_,lv,_,ev,_,rv,_,_⟩ := hrays p hp
    apply valueBound hSD hs.2.1 (hf2.of_le (by norm_num)) hCf
      (fun q hq => (show |partialV D φ q| ≤ scalarBound Λ r₀ M CZ Δ by
        have := fbound q hq; linarith [abs_nonneg (partialU D φ q)])) hv lv _ rv
    have := fZ _ ev
    linarith [abs_nonneg (partialU D φ (p.1,xiZ Z p)),abs_nonneg (partialV D φ (p.1,xiZ Z p))]
  have hκ : 0 ≤ lapseMixedBound Λ r₀ M CZ Δ := by unfold lapseMixedBound; positivity
  have wmixed : ∀ p ∈ S \ Z,
      |partialU D (partialV D (fun q => Real.log (Ω q))) p| ≤ lapseMixedBound Λ r₀ M CZ Δ :=
    fun p hp => lapseMixed_le hs (hSD hp.1) (hM p hp) (fbound p hp.1)
  have wder : ∀ p ∈ S,
      |partialU D (fun q => Real.log (Ω q)) p| ≤ CZ + lapseMixedBound Λ r₀ M CZ Δ * Δ ∧
      |partialV D (fun q => Real.log (Ω q)) p| ≤ CZ + lapseMixedBound Λ r₀ M CZ Δ * Δ := by
    intro p hp
    obtain ⟨hu,hv,lu,lv,eu,ev,ru,rv,nu,nv⟩ := hrays p hp
    obtain ⟨_,bu,bv⟩ := rayBounds hSD hs.2.1 hacc hw2 continuousOn_const
      ((contDiffOn_partialV (n := 1) hw2 hs.2.1).continuousOn.abs.mono hSD)
      wmixed (fun _ _ => le_rfl) wZ hu hv eu ev ru rv nu nv
    simp only [intervalIntegral.integral_const,smul_eq_mul] at bu bv
    have hmu := mul_le_mul_of_nonneg_right lu hκ
    have hmv := mul_le_mul_of_nonneg_right lv hκ
    exact ⟨by linarith,by linarith⟩
  have wvalue : ∀ p ∈ S, |Real.log (Ω p)| ≤
      CZ + Δ * (CZ + lapseMixedBound Λ r₀ M CZ Δ * Δ) := by
    intro p hp
    obtain ⟨_,hv,_,lv,_,ev,_,rv,_,_⟩ := hrays p hp
    apply valueBound hSD hs.2.1 (hw2.of_le (by norm_num))
      (show 0 ≤ CZ + lapseMixedBound Λ r₀ M CZ Δ * Δ by positivity)
      (fun q hq => (wder q hq).2) hv lv _ rv
    have := wZ _ ev
    linarith [abs_nonneg (partialU D (fun q => Real.log (Ω q)) (p.1,xiZ Z p)),
      abs_nonneg (partialV D (fun q => Real.log (Ω q)) (p.1,xiZ Z p))]
  intro p hp
  have br := rbound p hp
  have bf := fbound p hp
  have bfv := fvalue p hp
  have bw := wder p hp
  have bwv := wvalue p hp
  unfold firstOrderSize firstOrderBound
  linarith

end CriticalCollapse.Ap263

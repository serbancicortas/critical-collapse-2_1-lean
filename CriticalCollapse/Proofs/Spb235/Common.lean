module

public import CriticalCollapse.Proofs.Tn234.TrappedNbhd
public import CriticalCollapse.Proofs.Gt214.Rectangle
public import CriticalCollapse.Proofs.BpMon4.GT08
public import CriticalCollapse.Proofs.Geom.Slice

@[expose] public section

namespace CriticalCollapse.Spb235
open Set Filter Topology Geom

/-- Helper: the `v`-slice of a function
differentiable within `D` has derivative `partialV D f`. -/
theorem hasDerivWithinAt_vslice {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {I : Set ℝ} {u v : ℝ}
    (hf : DifferentiableWithinAt ℝ f D (u, v)) (hmap : ∀ s ∈ I, (u, s) ∈ D) :
    HasDerivWithinAt (fun s => f (u, s)) (partialV D f (u, v)) I v := by
  have hp : HasDerivWithinAt (fun s : ℝ => ((u, s) : ℝ × ℝ)) (0, 1) I v :=
    ((hasDerivAt_const v u).prodMk (hasDerivAt_id v)).hasDerivWithinAt
  simpa only [Function.comp_def, partialV] using hf.hasFDerivWithinAt.comp_hasDerivWithinAt v hp hmap

/-- Helper: the `u`-slice of a function differentiable within `D` has derivative `partialU D f`. -/
theorem hasDerivWithinAt_uslice {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {I : Set ℝ} {u v : ℝ}
    (hf : DifferentiableWithinAt ℝ f D (u, v)) (hmap : ∀ s ∈ I, (s, v) ∈ D) :
    HasDerivWithinAt (fun s => f (s, v)) (partialU D f (u, v)) I u := by
  have hp : HasDerivWithinAt (fun s : ℝ => ((s, v) : ℝ × ℝ)) (1, 0) I u :=
    ((hasDerivAt_id u).prodMk (hasDerivAt_const u v)).hasDerivWithinAt
  simpa only [Function.comp_def, partialU] using hf.hasFDerivWithinAt.comp_hasDerivWithinAt u hp hmap

/-- Helper: the area radius of a development is `C¹` within `D`. -/
theorem r_contDiffOn_one {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hd : IsDevelopment k Λ rIn φd D Ω2 r φ) :
    ContDiffOn ℝ 1 r D := by
  have hs := hd.2.2.2.2.2.1
  exact hs.2.2.2.1.of_le (by have hk := hs.1; norm_cast at hk ⊢; omega)

/-- Helper: the area radius of a development is continuous within `D`. -/
theorem r_continuousOn {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hd : IsDevelopment k Λ rIn φd D Ω2 r φ) :
    ContinuousOn r D := (r_contDiffOn_one hd).continuousOn

/-- Helper: `r` is differentiable within `D` at each point of `D`. -/
theorem r_diffWithinAt {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hd : IsDevelopment k Λ rIn φd D Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ D) :
    DifferentiableWithinAt ℝ r D p :=
  (r_contDiffOn_one hd).differentiableOn (by norm_num) p hp

/-- Helper: along a vertical segment of `D` on which `∂_v r ≤ 0`, `r(u, ·)` is non-increasing. -/
theorem r_antitoneOn_v {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hd : IsDevelopment k Λ rIn φd D Ω2 r φ) {u a b : ℝ}
    (hseg : ∀ t ∈ Icc a b, ((u, t) : ℝ × ℝ) ∈ D)
    (hneg : ∀ t ∈ Icc a b, partialV D r (u, t) ≤ 0) :
    AntitoneOn (fun t => r (u, t)) (Icc a b) := by
  have hmaps : MapsTo (fun s : ℝ => ((u, s) : ℝ × ℝ)) (Icc a b) D := fun t ht => hseg t ht
  have hcont : ContinuousOn (fun t => r (u, t)) (Icc a b) :=
    (r_continuousOn hd).comp (by fun_prop) hmaps
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hcont
    (f' := fun t => partialV D r (u, t)) ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx ⊢
    exact hasDerivWithinAt_vslice (r_diffWithinAt hd (hseg x (Ioo_subset_Icc_self hx)))
      (fun s hs => hseg s (Ioo_subset_Icc_self hs))
  · intro x hx
    rw [interior_Icc] at hx
    exact hneg x (Ioo_subset_Icc_self hx)

/-- Helper (GT-08(b), `∂_u r < 0`): along a horizontal segment of `D`, `r(·, v)` is non-increasing
(`Λ < 0`). -/
theorem r_antitoneOn_u {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hd : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0) {v a b : ℝ}
    (hseg : ∀ s ∈ Icc a b, ((s, v) : ℝ × ℝ) ∈ D) :
    AntitoneOn (fun s => r (s, v)) (Icc a b) := by
  have hmaps : MapsTo (fun s : ℝ => ((s, v) : ℝ × ℝ)) (Icc a b) D := fun t ht => hseg t ht
  have hcont : ContinuousOn (fun s => r (s, v)) (Icc a b) :=
    (r_continuousOn hd).comp (by fun_prop) hmaps
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hcont
    (f' := fun s => partialU D r (s, v)) ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx ⊢
    exact hasDerivWithinAt_uslice (r_diffWithinAt hd (hseg x (Ioo_subset_Icc_self hx)))
      (fun s hs => hseg s (Ioo_subset_Icc_self hs))
  · intro x hx
    rw [interior_Icc] at hx
    exact (BpMon4.gt08_complete hd hΛ).2.1 _ (hseg x (Ioo_subset_Icc_self hx)) |>.le

/-- Helper (GT-26(c) at `b_Γ = {(t*,t*)}`): under (H), `[0,t*) × {t*} ⊆ D`. -/
theorem hline_of_max {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hm : IsMaximalDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {tS : ℝ} (hb : centerEndpoint D = {((tS, tS) : ℝ × ℝ)}) :
    ∀ u, 0 ≤ u → u < tS → ((u, tS) : ℝ × ℝ) ∈ D := by
  have hd := hm.1
  have hne : D ≠ domainOfDependence rIn :=
    ((Fs224.gt26ab hd).2.2).mpr ⟨_, hb ▸ Set.mem_singleton _⟩
  obtain ⟨-, -, -, hend⟩ := Fs224.gt26_proper_centre hd hne
  have htime : Fs224.centreTime D = tS := by
    have h1 : ((Fs224.centreTime D, Fs224.centreTime D) : ℝ × ℝ) = (tS, tS) := by
      have := hend ▸ hb
      exact Set.singleton_eq_singleton_iff.mp this
    exact congrArg Prod.fst h1
  have hmem : ((Fs224.centreTime D, Fs224.centreTime D) : ℝ × ℝ) ∈ centerEndpoint D := by
    rw [hend]; exact Set.mem_singleton _
  have h := ((Fs224.gt26 hd hΛ).2.2.1 hm hmem).1
  rw [htime] at h
  exact h

section Slice

variable {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}

/-- Helper (SPB-SLICE(a)): for `u ∈ [0,t*)`, `t* < β(u) ≤ 2 r_in`. -/
theorem slice_beta_bounds (hd : IsDevelopment k Λ rIn φd D Ω2 r φ) {tS : ℝ}
    (hb : centerEndpoint D = {((tS, tS) : ℝ × ℝ)}) (htS : tS < 2 * rIn)
    (hline : ∀ u, 0 ≤ u → u < tS → ((u, tS) : ℝ × ℝ) ∈ D) {u : ℝ} (hu0 : 0 ≤ u) (hut : u < tS) :
    tS < sliceBeta rIn D u ∧ sliceBeta rIn D u ≤ 2 * rIn := by
  rcases (spbSlice_partsABC hd hb htS hline).1.2.1 u hu0 hut with h | h
  · rw [h.2]; exact ⟨htS, le_rfl⟩
  · exact ⟨h.2.1, h.2.2⟩

/-- Helper (SPB-SLICE(a)): for `u ∈ [0,t*)`, `u ≤ v < β(u)` gives `(u,v) ∈ D`. -/
theorem slice_mem_of_lt (hd : IsDevelopment k Λ rIn φd D Ω2 r φ) {tS : ℝ}
    (hb : centerEndpoint D = {((tS, tS) : ℝ × ℝ)}) (htS : tS < 2 * rIn)
    (hline : ∀ u, 0 ≤ u → u < tS → ((u, tS) : ℝ × ℝ) ∈ D) {u v : ℝ} (hu0 : 0 ≤ u) (hut : u < tS)
    (huv : u ≤ v) (hv : v < sliceBeta rIn D u) : ((u, v) : ℝ × ℝ) ∈ D := by
  rcases (spbSlice_partsABC hd hb htS hline).1.2.1 u hu0 hut with h | h
  · have : v ∈ {v | ((u, v) : ℝ × ℝ) ∈ D} := by
      rw [h.1]; exact ⟨huv, by rw [h.2] at hv; exact hv.le⟩
    exact this
  · have : v ∈ {v | ((u, v) : ℝ × ℝ) ∈ D} := by
      rw [h.1]; exact ⟨huv, hv⟩
    exact this

/-- Helper (SPB-SLICE(a)): for `u ∈ [0,t*)` with `(u, 2 r_in) ∉ D`, the slice is `D_u = [u, β(u))`. -/
theorem slice_mem_iff_of_not_top (hd : IsDevelopment k Λ rIn φd D Ω2 r φ) {tS : ℝ}
    (hb : centerEndpoint D = {((tS, tS) : ℝ × ℝ)}) (htS : tS < 2 * rIn)
    (hline : ∀ u, 0 ≤ u → u < tS → ((u, tS) : ℝ × ℝ) ∈ D) {u : ℝ} (hu0 : 0 ≤ u) (hut : u < tS)
    (h2 : ((u, 2 * rIn) : ℝ × ℝ) ∉ D) {v : ℝ} :
    ((u, v) : ℝ × ℝ) ∈ D ↔ u ≤ v ∧ v < sliceBeta rIn D u := by
  rcases (spbSlice_partsABC hd hb htS hline).1.2.1 u hu0 hut with h | h
  · exfalso
    apply h2
    have : (2 * rIn) ∈ {v | ((u, v) : ℝ × ℝ) ∈ D} := by
      rw [h.1]; exact ⟨by linarith, le_rfl⟩
    exact this
  · have := congrArg (fun S => v ∈ S) h.1
    simpa using this

end Slice

end CriticalCollapse.Spb235

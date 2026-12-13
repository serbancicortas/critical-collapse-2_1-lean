module

public import CriticalCollapse.Proofs.LocexJet3.LocalRegularity

@[expose] public section

namespace CriticalCollapse.LocexJet3

open Set Finset Filter Topology LocexLean LocexJet2 Loc4 Loc4b
open scoped ContDiff

/-- Graph node LOCEX-JET: local classical regularity
at a given order supplies every lower order on the same source half-box. -/
theorem locexJet_regular_of_le {K : Set (ℝ × ℝ)} {I : Set ℝ}
    {f : ℝ × ℝ → ℝ} {n m : ℕ∞} (hf : CentreRegularity K I f n) (hmn : m ≤ n) :
    CentreRegularity K I f m := by
  intro t ht
  obtain ⟨h,hh,hs,hr⟩ := hf t ht
  exact ⟨h,hh,hs,hr.of_le (by exact_mod_cast hmn)⟩

/-- Graph node LOCEX-JET, J-r:
the explicit radius recursion under only centre-local r C^(l+2) and W C^l. -/
theorem locexJet_radius_local {K : Set (ℝ × ℝ)} {I : Set ℝ}
    (hI : IsOpen I) {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations (radialDomain K) I Λ r W φ F) (l : ℕ)
    (hr : CentreRegularity K I r (l+2)) (hW : CentreRegularity K I W l) :
  ∀ t ∈ I, centreJet (radialDomain K) r (l+2) t =
    derivWithin (derivWithin (centreJet (radialDomain K) r l) I) I t +
    2 * |Λ| * ∑ i ∈ range (l+1), (l.choose i : ℝ)*(centreJet (radialDomain K) r i t*centreJet (radialDomain K) W (l-i) t) := by
  obtain ⟨U,hU,hc,hs,hrU,hWU⟩ := locexJet_regular_pair hr hW
  exact locexJet_radius_recursion_transfer (locexJet_physical_jets hU hc hs)
    (locexJet_radius_equations (locexJet_halfDomain hU hI hc)
      (locexJet_physical_equations hU hc hs h) l hrU hWU)

/-- Graph node LOCEX-JET, J-W:
the explicit source multinomial formula under centre-local W C^(l+2), φ C^(l+1).
No radius regularity is assumed. -/
theorem locexJet_lapse_local {K : Set (ℝ × ℝ)} {I : Set ℝ}
    (hI : IsOpen I) {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations (radialDomain K) I Λ r W φ F) (l : ℕ)
    (hW : CentreRegularity K I W (l+2)) (hφ : CentreRegularity K I φ (l+1)) :
  ∀ t ∈ I, centreJet (radialDomain K) W (l+2) t =
    -(∑ i ∈ range l, (l.choose i : ℝ)*(centreJet (radialDomain K) W (l-i) t*centreJet (radialDomain K) W (i+2) t)) +
    (∑ i ∈ range (l+1), (l.choose i : ℝ)*
      (centreJet (radialDomain K) W (l-i) t*derivWithin (derivWithin (centreJet (radialDomain K) W i) I) I t +
      centreJet (radialDomain K) W (l-i+1) t*centreJet (radialDomain K) W (i+1) t -
      derivWithin (centreJet (radialDomain K) W (l-i)) I t*derivWithin (centreJet (radialDomain K) W i) I t)) +
    (∑ i ∈ range (l+1), ∑ j ∈ range (l-i+1), ∑ k ∈ range (i+1),
      ((({l-i-j,j} : Multiset ℕ)+{i-k,k}).multinomial : ℝ)*
        (centreJet (radialDomain K) W (l-i-j) t*centreJet (radialDomain K) W j t*
          (derivWithin (centreJet (radialDomain K) φ (i-k)) I t*derivWithin (centreJet (radialDomain K) φ k) I t -
            centreJet (radialDomain K) φ (i-k+1) t*centreJet (radialDomain K) φ (k+1) t))) +
    2 * |Λ| * (∑ i ∈ range (l+1), ∑ j ∈ range (l-i+1),
      ((({l-i-j,j} : Multiset ℕ)+{i}).multinomial : ℝ)*
        (centreJet (radialDomain K) W (l-i-j) t*centreJet (radialDomain K) W j t*centreJet (radialDomain K) W i t)) := by
  obtain ⟨U,hU,hc,hs,hWU,hφU⟩ := locexJet_regular_pair hW hφ
  exact locexJet_lapse_multinomial_of_trace
    (locexJet_lapse_recursion_transfer (locexJet_physical_jets hU hc hs)
      (locexJet_lapse_domain (locexJet_halfDomain hU hI hc)
        (locexJet_physical_equations hU hc hs h) l hWU hφU))

/-- Graph node LOCEX-JET, J-φ:
the explicit reviewed scalar formula under centre-local r C^(l+2), φ C^(l+3).
The r₂ correction is retained at precisely this independent finite regularity. -/
theorem locexJet_scalar_local {K : Set (ℝ × ℝ)} {I : Set ℝ}
    (hI : IsOpen I) {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations (radialDomain K) I Λ r W φ F) (l : ℕ)
    (hr : CentreRegularity K I r (l+2)) (hφ : CentreRegularity K I φ (l+3)) :
  ∀ t ∈ I, (l+2 : ℝ)*centreJet (radialDomain K) φ (l+2) t =
    (l+1 : ℝ)*derivWithin (derivWithin (centreJet (radialDomain K) φ l) I) I t -
    (l+1 : ℝ)*centreJet (radialDomain K) r 2 t*centreJet (radialDomain K) φ (l+1) t -
    ∑ i ∈ range l, ((l+1).choose i : ℝ)*
      (centreJet (radialDomain K) r (l+1-i) t*(centreJet (radialDomain K) φ (i+2) t -
        derivWithin (derivWithin (centreJet (radialDomain K) φ i) I) I t) +
      centreJet (radialDomain K) r (l+2-i) t*centreJet (radialDomain K) φ (i+1) t -
      derivWithin (centreJet (radialDomain K) r (l+1-i)) I t*derivWithin (centreJet (radialDomain K) φ i) I t) := by
  obtain ⟨U,hU,hc,hs,hrU,hφU⟩ := locexJet_regular_pair hr hφ
  have he := locexJet_physical_equations hU hc hs h
  exact locexJet_scalar_corrected_transfer (locexJet_physical_jets hU hc hs)
    (locexJet_scalar_domain (locexJet_halfDomain hU hI hc) l hrU hφU he.scalar_wave
      (fun t ht => ⟨(he.centre_data t ht).1,(he.centre_data t ht).2.1⟩))

/-- Graph node LOCEX-JET: J-r at zero
implies r₂=0 with only local radius C² and local lapse continuity. -/
theorem locexJet_radius_two_local {K : Set (ℝ × ℝ)} {I : Set ℝ}
    (hI : IsOpen I) {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations (radialDomain K) I Λ r W φ F)
    (hr : CentreRegularity K I r 2) (hW : CentreRegularity K I W 0) :
    ∀ t ∈ I, centreJet (radialDomain K) r 2 t = 0 := by
  intro t ht
  have he := locexJet_radius_local hI h 0 hr hW t ht
  have hz : ∀ s ∈ I, centreJet (radialDomain K) r 0 s = 0 :=
    fun s hs => (h.centre_data s hs).1
  rw [locexJet_second_of_constant hz ht] at he
  simpa [centreJet,(h.centre_data t ht).1] using he

/-- Graph node LOCEX-JET: the paper scalar
formula follows on invoking zero-order J-r, with only local lapse continuity. -/
theorem locexJet_scalar_paper_local {K : Set (ℝ × ℝ)} {I : Set ℝ}
    (hI : IsOpen I) {Λ : ℝ} {r W φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (h : CentreJetEquations (radialDomain K) I Λ r W φ F) (l : ℕ)
    (hr : CentreRegularity K I r (l+2)) (hφ : CentreRegularity K I φ (l+3))
    (hW : CentreRegularity K I W 0) :
  ∀ t ∈ I, (l+2 : ℝ)*centreJet (radialDomain K) φ (l+2) t =
    (l+1 : ℝ)*derivWithin (derivWithin (centreJet (radialDomain K) φ l) I) I t -
    ∑ i ∈ range l, ((l+1).choose i : ℝ)*
      (centreJet (radialDomain K) r (l+1-i) t*(centreJet (radialDomain K) φ (i+2) t -
        derivWithin (derivWithin (centreJet (radialDomain K) φ i) I) I t) +
      centreJet (radialDomain K) r (l+2-i) t*centreJet (radialDomain K) φ (i+1) t -
      derivWithin (centreJet (radialDomain K) r (l+1-i)) I t*derivWithin (centreJet (radialDomain K) φ i) I t) := by
  intro t ht
  have he := locexJet_scalar_local hI h l hr hφ t ht
  have htwo := locexJet_radius_two_local hI h (locexJet_regular_of_le hr (by exact_mod_cast (by omega : 2 ≤ l+2))) hW
  rw [htwo t ht] at he
  simpa only [mul_zero,zero_mul,sub_zero] using he

end CriticalCollapse.LocexJet3

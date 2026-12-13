module

public import CriticalCollapse.Proofs.DoubleNull.GT32
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.CentreExt.RhoTCoordinates
public import CriticalCollapse.Proofs.BPIds2.Geometry

@[expose] public section
namespace CriticalCollapse.GtMisc
open Set DoubleNull

/--: translation identifying the centre (s,s)
with the origin, applied in both null coordinates. -/
def shiftPoint (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (s+p.1,s+p.2)

/-- Graph node GT-19#continuation-sup:
translation is an increasing diffeomorphism on the whole real interval. -/
theorem gt19_translation_diffeo (m : ℕ) (s : ℝ) :
    IsIncrDiffeoOn m (fun x => s+x) (fun x => x-s) univ univ where
  ordConnected := ordConnected_univ
  ordConnected' := ordConnected_univ
  nontrivial := Set.nontrivial_univ
  mapsTo := fun _ _ => mem_univ _
  mapsTo_inv := fun _ _ => mem_univ _
  leftInvOn := fun _ _ => by ring
  rightInvOn := fun _ _ => by ring
  contDiffOn := (contDiff_const.add contDiff_id).contDiffOn
  contDiffOn_inv := (contDiff_id.sub contDiff_const).contDiffOn
  strictMonoOn := fun _ _ _ _ h => by linarith

/-- Graph node GT-19#continuation-sup:
translation of the origin-centred triangle is precisely the triangle at s. -/
theorem gt19_shift_triangle (s d : ℝ) :
    shiftPoint s '' CentreExt.centreTriangle 0 d=CentreExt.centreTriangle s (s+d) := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    change s ≤ s+q.1 ∧ s+q.1 ≤ s+q.2 ∧ s+q.2 ≤ s+d
    exact ⟨by linarith [hq.1],by linarith [hq.2.1],by linarith [hq.2.2]⟩
  · intro hp
    refine ⟨(p.1-s,p.2-s),?_,?_⟩
    · exact ⟨by linarith [hp.1],by linarith [hp.2.1],by linarith [hp.2.2]⟩
    · exact Prod.ext (by dsimp [shiftPoint]; ring) (by dsimp [shiftPoint]; ring)

/-- Graph node GT-19#continuation-sup:
the frozen solution translates to the origin triangle by landed GT-32;
regularity remains ContDiffOn, with no global extension assumption. -/
theorem gt19_solution_shift {k : ℕ} {Λ s d : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution k Λ (CentreExt.centreTriangle s (s+d)) Ω2 r φ) :
    IsDoubleNullSolution k Λ (CentreExt.centreTriangle 0 d)
      (fun p => Ω2 (shiftPoint s p)) (fun p => r (shiftPoint s p))
      (fun p => φ (shiftPoint s p)) := by
  let R : IsNullReparam (k+1) (fun x => s+x) (fun x => x-s)
      (fun x => s+x) (fun x => x-s) univ univ univ univ
      (CentreExt.centreTriangle 0 d) (CentreExt.centreTriangle s (s+d)) :=
    ⟨gt19_translation_diffeo _ s,gt19_translation_diffeo _ s,
      fun _ _ => ⟨mem_univ _,mem_univ _⟩,(gt19_shift_triangle s d).symm⟩
  have hder : ∀ x : ℝ, derivWithin (fun x => s+x) univ x=1 := by
    intro x
    simp
  exact (isDoubleNullSolution_reparam_iff R (fun _ _ => rfl) (fun _ _ => rfl)
    (fun p _ => by rw [hder,hder]; simp [shiftPoint])).mp h

/-- Graph node GT-19#continuation-sup:
translation preserves the Hawking mass computed with the within-domain derivatives. -/
theorem gt19_mass_shift {k : ℕ} {Λ s d : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution k Λ (CentreExt.centreTriangle s (s+d)) Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ CentreExt.centreTriangle 0 d) :
    hawkingMass Λ (CentreExt.centreTriangle s (s+d)) Ω2 r (shiftPoint s p)=
      hawkingMass Λ (CentreExt.centreTriangle 0 d)
        (fun p => Ω2 (shiftPoint s p)) (fun p => r (shiftPoint s p)) p := by
  let R : IsNullReparam (k+1) (fun x => s+x) (fun x => x-s)
      (fun x => s+x) (fun x => x-s) univ univ univ univ
      (CentreExt.centreTriangle 0 d) (CentreExt.centreTriangle s (s+d)) :=
    ⟨gt19_translation_diffeo _ s,gt19_translation_diffeo _ s,
      fun _ _ => ⟨mem_univ _,mem_univ _⟩,(gt19_shift_triangle s d).symm⟩
  have hder : ∀ x : ℝ, derivWithin (fun x => s+x) univ x=1 := by intro x; simp
  exact (hawkingMass_sign_reparam R (fun _ _ => rfl) (fun _ _ => rfl)
    (fun p _ => by rw [hder,hder]; simp [shiftPoint]) (gt19_solution_shift h) hp).1

/-- Graph node GT-19#continuation-sup:
the regular-centre conditions translate with the solution, including mass zero. -/
theorem gt19_regularCentre_shift {Λ s d : ℝ} (hd : 0 < d)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle s (s+d)) Ω2 r φ)
    (hRC : BPIds2.RegularCentre Λ (CentreExt.centreTriangle s (s+d)) Ω2 r φ) :
    BPIds2.RegularCentre Λ (CentreExt.centreTriangle 0 d)
      (fun p => Ω2 (shiftPoint s p)) (fun p => r (shiftPoint s p))
      (fun p => φ (shiftPoint s p)) := by
  have hs := gt19_solution_shift h
  have hmap : MapsTo (shiftPoint s) (CentreExt.centreTriangle 0 d)
      (CentreExt.centreTriangle s (s+d)) := by
    intro p hp
    rw [← gt19_shift_triangle s d]
    exact mem_image_of_mem _ hp
  refine ⟨hs.2.1,hs.2.2.2.1.of_le (by norm_num),hs.2.2.1.of_le (by norm_num),
    hs.2.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.2.1,
    fun p hp => hp.2.1,fun p hp => hRC.radiusNonneg _ (hmap hp),?_,?_,?_,
    fun p hp => (hs.2.2.2.2.2.2 p hp).1,fun p hp => (hs.2.2.2.2.2.2 p hp).2.1⟩
  · simpa only [univ_inter] using BPIds2.gt04_segments_inter_centreTriangle hd (U := univ) isOpen_univ
  · intro t ht
    exact hRC.radiusZero (s+t) (hmap ht)
  · intro t ht
    exact (gt19_mass_shift h ht).symm.trans (hRC.massZero (s+t) (hmap ht))

/-- Graph node GT-19#continuation-sup:
a C^k frozen solution with k≥2 is a C² frozen solution. -/
theorem gt19_solution_two {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution k Λ D Ω2 r φ) : IsDoubleNullSolution 2 Λ D Ω2 r φ := by
  have hk2 : (2 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast h.1
  have hk3 : (3 : WithTop ℕ∞) ≤ ((k+1 : ℕ) : WithTop ℕ∞) := by
    have hk := h.1; norm_cast at hk ⊢; omega
  exact ⟨le_rfl,h.2.1,h.2.2.1.of_le hk2,h.2.2.2.1.of_le hk3,
    h.2.2.2.2.1.of_le hk2,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩

/-- Graph node GT-19#continuation-sup:
restriction from an actual development supplies every regular-centre condition
on a translated closed triangle, with the derivative domains correctly changed. -/
theorem gt19_regularCentre_restrict {k : ℕ} {Λ rIn s d : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hd : 0 < d)
    (hsub : CentreExt.centreTriangle s (s+d) ⊆ D) :
    IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle s (s+d)) Ω2 r φ ∧
      BPIds2.RegularCentre Λ (CentreExt.centreTriangle s (s+d)) Ω2 r φ := by
  let Q := CentreExt.centreTriangle s (s+d)
  have hQ : UniqueDiffOn ℝ Q := CentreExt.uniqueDiffOn_centreTriangle (by linarith)
  have hs := gt19_solution_two hdev.2.2.2.2.2.1
  have hsol := Model2.isDoubleNullSolution_mono hs hsub hQ
  refine ⟨hsol,hQ,hsol.2.2.2.1.of_le (by norm_num),hsol.2.2.1.of_le (by norm_num),
    hsol.2.2.2.2.1.of_le (by norm_num),hsol.2.2.2.2.2.1,
    fun p hp => hp.2.1,fun p hp => (hdev.2.2.2.2.2.2.1 p (hsub hp)).1,?_,?_,?_,
    fun p hp => (hsol.2.2.2.2.2.2 p hp).1,fun p hp => (hsol.2.2.2.2.2.2 p hp).2.1⟩
  · simpa only [univ_inter] using BPIds2.gt04_segments_inter_centreTriangle
      (show s < s+d by linarith) (U := univ) isOpen_univ
  · intro t ht
    exact (hdev.2.2.2.2.2.2.1 (t,t) (hsub ht)).2.mpr rfl
  · intro t ht
    have hdif := hs.2.2.2.1.differentiableOn (by norm_num) (t,t) (hsub ht)
    have hU := Model2.partialU_subset hsub hQ ht hdif
    have hV := Model2.partialV_subset hsub hQ ht hdif
    have hmass := hdev.2.2.2.2.2.2.2.1 (t,t) (hsub ht) rfl
    simpa only [hawkingMass,hU,hV] using hmass

end CriticalCollapse.GtMisc

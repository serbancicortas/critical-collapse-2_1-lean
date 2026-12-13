module

public import CriticalCollapse.Proofs.P51x289.Restriction
public import CriticalCollapse.Proofs.P51x289.Mix
public import CriticalCollapse.Proofs.ExtOwnerC.FamilyJets

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.SealP52
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region (L1837–1842):
open localization preserves the frozen first partials. -/
theorem partials_open {D O : Set (ℝ × ℝ)} (hO : IsOpen O)
    {p : ℝ × ℝ} (hp : p ∈ O) (f : ℝ × ℝ → ℝ) :
    partialU (D ∩ O) f p = partialU D f p ∧
    partialV (D ∩ O) f p = partialV D f p := by
  have hh := fderivWithin_inter (𝕜 := ℝ) (f := f) (s := D) (hO.mem_nhds hp)
  exact ⟨congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0)) hh,
    congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) hh⟩

/-- Graph node P:main-proposition-auxiliary-exterior-region (L1837–1842):
open localization preserves every frozen normal jet. -/
theorem normal_open {D O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (f : ℝ × ℝ → ℝ) (j : ℕ) :
    EqOn ((partialV (D ∩ O))^[j] f) ((partialV D)^[j] f) (D ∩ O) := by
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j hj =>
    intro p hp
    simp only [Function.iterate_succ_apply']
    rw [Calc.partialV_congr hj hp,(partials_open hO hp.2 _).2]

/-- Graph node P:main-proposition-auxiliary-exterior-region (L1837–1842):
open localization preserves the mixed second partial. -/
theorem mixed_open {D O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (f : ℝ × ℝ → ℝ) :
    EqOn (partialU (D ∩ O) (partialV (D ∩ O) f))
      (partialU D (partialV D f)) (D ∩ O) := by
  intro p hp
  rw [Calc.partialU_congr (fun q hq => (partials_open hO hq.2 f).2) hp,
    (partials_open hO hp.2 _).1]

/-- Graph node P:main-proposition-auxiliary-exterior-region (L1837–1842):
where the radius is positive, all three mixed PDE expressions have their
source regularity, including the additional radius derivative. -/
theorem positive_mixed_neighborhood {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω r φ) :
    ∃ O : Set (ℝ × ℝ), IsOpen O ∧
      (∀ p ∈ D, p ∈ O ↔ 0 < r p) ∧
      ContDiffOn ℝ (k-1 : ℕ) (partialU D (partialV D φ)) (D ∩ O) ∧
      ContDiffOn ℝ (k-1 : ℕ) (partialU D (partialV D (fun p => Real.log (Ω p)))) (D ∩ O) ∧
      ContDiffOn ℝ k (partialU D (partialV D r)) (D ∩ O) := by
  obtain ⟨O,hO,hEq⟩ := continuousOn_iff'.mp hs.2.2.2.1.continuousOn (Ioi 0) isOpen_Ioi
  have hmem (p : ℝ × ℝ) (hp : p ∈ D) : p ∈ O ↔ 0 < r p := by
    have he := Set.ext_iff.mp hEq p
    simpa only [mem_inter_iff,mem_preimage,mem_Ioi,hp,and_true,true_and] using he.symm
  have hs' := Model2.isDoubleNullSolution_mono hs inter_subset_left (hs.2.1.inter hO)
  have hpos : ∀ p ∈ D ∩ O, 0 < r p := fun p hp => (hmem p hp.1).mp hp.2
  obtain ⟨hφ,hl,hr,heφ,hel,her⟩ := Bnc04b.auxiliarySources hs' hpos
  refine ⟨O,hO,hmem,?_,?_,?_⟩
  · exact hφ.congr (fun p hp => (mixed_open hO φ hp).symm.trans (heφ hp))
  · exact hl.congr (fun p hp => (mixed_open hO _ hp).symm.trans (hel hp))
  · exact hr.congr (fun p hp => (mixed_open hO r hp).symm.trans (her hp))

/-- Graph node P:main-proposition-auxiliary-exterior-region (L1837–1842):
commuted mixed expressions restrict to a compact positive-radius collar.
This includes the top order, using regularity of the PDE expression. -/
theorem mixedWord_subset {N j : ℕ} {D Q O : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} (hO : IsOpen O) (hsub : Q ⊆ D ∩ O)
    (hD : UniqueDiffOn ℝ D) (hQ : UniqueDiffOn ℝ Q)
    (hf : ContDiffOn ℝ 2 f D)
    (hH : ContDiffOn ℝ N (partialU D (partialV D f)) (D ∩ O))
    (hj : j ≤ N) :
    EqOn ((partialV Q)^[j] (partialU Q (partialV Q f)))
      ((partialV D)^[j] (partialU D (partialV D f))) Q := by
  have hQD : Q ⊆ D := hsub.trans inter_subset_left
  have he := P51x289.mixed_subset hQD hQ hD 1 hf
  simp only [Function.iterate_one] at he
  intro p hp
  rw [Calc.iterate_partialV_congr j he hp]
  have hN := P51x289.normal_subset hsub hQ (hD.inter hO) j
    (hH.of_le (by exact_mod_cast hj)) hp
  have ho := normal_open hO (partialU D (partialV D f)) j (hsub hp)
  exact hN.trans ho

/-- Graph node P:main-proposition-auxiliary-exterior-region (L1837–1842):
a compact positive portion of the bottom cone has a positive past collar. -/
theorem positive_collar {a b S : ℝ} {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hab : a < b) (hS : 0 < S) (hsub : Icc a b ×ˢ Icc (-S) 0 ⊆ D)
    (hr : ContinuousOn r D) (hpos : ∀ u ∈ Icc a b, 0 < r (u,0)) :
    ∃ t > 0, Icc a b ×ˢ Icc (-t) 0 ⊆ D ∧
      ∀ p ∈ Icc a b ×ˢ Icc (-t) 0, 0 < r p := by
  let P := fun p : ℝ × ℝ =>
    ((projIcc a b hab.le p.1 : ℝ),(projIcc (-S) 0 (by linarith) p.2 : ℝ))
  have hP : Continuous P := by dsimp [P]; fun_prop
  have hPmem (p : ℝ × ℝ) : P p ∈ Icc a b ×ˢ Icc (-S) 0 :=
    ⟨(projIcc a b hab.le p.1).property,(projIcc (-S) 0 (by linarith) p.2).property⟩
  have hPeq (p : ℝ × ℝ) (hp : p ∈ Icc a b ×ˢ Icc (-S) 0) : P p = p := by
    apply Prod.ext
    · exact congrArg Subtype.val (projIcc_of_mem hab.le hp.1)
    · exact congrArg Subtype.val (projIcc_of_mem (show -S ≤ (0:ℝ) by linarith) hp.2)
  let G := fun p => r (P p)
  have hG : Continuous G := hr.comp_continuous hP (fun p => hsub (hPmem p))
  have hcone : Icc a b ×ˢ ({0} : Set ℝ) ⊆ {p | 0 < G p} := by
    intro p hp
    have hp0 : p.2 = 0 := mem_singleton_iff.mp hp.2
    dsimp [G]
    rw [hPeq p ⟨hp.1,by rw [hp0]; constructor <;> linarith⟩]
    simpa only [← hp0] using hpos p.1 hp.1
  obtain ⟨d,hd,hdsub⟩ := (isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open
    (isOpen_lt continuous_const hG) hcone
  have hsmall : Icc a b ×ˢ Icc (-(min S (d/2))) 0 ⊆ Icc a b ×ˢ Icc (-S) 0 := by
    intro p hp
    exact ⟨hp.1,by constructor <;> linarith [hp.2.1,hp.2.2,min_le_left S (d/2)]⟩
  refine ⟨min S (d/2),lt_min hS (by linarith),hsmall.trans hsub,?_⟩
  intro p hp
  have hmem : p ∈ Metric.thickening d (Icc a b ×ˢ ({0} : Set ℝ)) := by
    apply Metric.mem_thickening_iff.mpr
    refine ⟨(p.1,0),⟨hp.1,by simp⟩,?_⟩
    rw [Prod.dist_eq]
    simp only [dist_self,Real.dist_eq,sub_zero]
    have hv : |p.2| < d := by
      rw [abs_of_nonpos hp.2.2]
      linarith [hp.2.1,min_le_right S (d/2)]
    exact max_lt hd hv
  have hh := hdsub hmem
  dsimp [G] at hh
  rwa [hPeq p (hsmall hp)] at hh

end CriticalCollapse.SealP52

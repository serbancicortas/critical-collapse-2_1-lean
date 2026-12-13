module

public import CriticalCollapse.Proofs.RiEps.BackgroundGammaSecondRegistered

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull Ri211 Riabc272 Rij276

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3): all five
background gamma rows with one C(n,Lambda) and common positive cutoff
fixed before both signs of c, the cone and primitive C3 source fields.
The second-u row retains its logarithmic factor. Landed RR-63A-U and
centre-derived scalar/lapse transport discharge all background numerical
inputs; no unproved numerical predecessor is assumed here. -/
theorem background_gamma_campaign {n : ℕ} {Lambda : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0) :
    ∃ U0 ∈ Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      ∀ uIn < (0 : ℝ), |uIn| ≤ U0 → ∀ O r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Lambda
        (regionK (c^2) ((4 : ℝ)^(zC c-1)*|Lambda|^(1/c^2)) uIn) O r phi →
      HasCenterData (regionK (c^2) ((4 : ℝ)^(zC c-1)*|Lambda|^(1/c^2)) uIn)
        (phiCenterLog c) O r phi →
      let D := regionK (c^2) ((4 : ℝ)^(zC c-1)*|Lambda|^(1/c^2)) uIn
      let G := fun q => O q/partialV D r q
      ∀ p ∈ D,
      |G p| ≤ C*|p.1/p.2|^(c^2) ∧
      |partialU D G p| ≤ C*|p.1/p.2|^(c^2)/|p.1| ∧
      |partialV D G p| ≤ C*|p.1/p.2|^(c^2)/|p.2| ∧
      |partialU D (partialV D G) p| ≤ C*|p.1/p.2|^(c^2)/(|p.1| *|p.2|) ∧
      |partialU D (partialU D G) p| ≤ C*|p.1/p.2|^(c^2)/|p.1|^2*(1+Real.log |p.1/p.2|) := by
  let q : ℝ := (2*(n : ℝ)-1)/(2*(n : ℝ))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := div_pos (by linarith only [hn4]) (by positivity)
  let c0 := Real.sqrt q
  have hc0 : c0^2 = q := Real.sq_sqrt hq.le
  have hparam (d : ℝ) (hd : d^2 = q) :
      (d^2,(4 : ℝ)^(zC d-1)*|Lambda|^(1/d^2)) ∈ campaignParameters n Lambda := by
    have hdeq : d^2 = 1-1/(2*(n : ℝ)) := by rw [hd]; dsimp [q]; field_simp [hn0.ne']
    have hdl : (3/4 : ℝ) ≤ d^2 := by
      rw [hd]
      apply (le_div_iff₀ (by positivity : 0 < 2*(n : ℝ))).2
      nlinarith only [hn4]
    have hdpos : 0 < d^2 := by linarith only [hdl]
    refine ⟨(d^2,zC d-1),⟨⟨hdl,hdeq.le⟩,?_,?_⟩,rfl⟩
    · unfold zC
      have hi : 1/(2*d^2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [hdl])
      linarith only [hi]
    · unfold zC
      have hi : 0 ≤ 1/(2*d^2) := by positivity
      linarith only [hi]
  obtain ⟨Up,hUp,Cp,hCp,Hp⟩ := background_gamma_second_registered hn hLambda (hparam c0 hc0)
  obtain ⟨Um,hUm,Cm,hCm,Hm⟩ := background_gamma_second_registered hn hLambda
    (hparam (-c0) (by simpa only [neg_sq] using hc0))
  let U0 := min Up Um
  let C := max Cp Cm
  refine ⟨U0,⟨lt_min hUp.1 hUm.1,(min_le_left _ _).trans hUp.2⟩,
    C,hCp.trans_le (le_max_left _ _),?_⟩
  intro c hc uIn huIn hcut O r phi hs hd D G p hp
  have hLam : 0 < |Lambda| := abs_pos.mpr hLambda.ne
  have hK : 0 < (4 : ℝ)^(zC c-1)*|Lambda|^(1/c^2) := by positivity
  have hv : p.2 < 0 := (regionK_subset_D0 hK hp).2
  have hX : 1 ≤ |p.1/p.2| := by
    rw [abs_div]
    exact (one_le_div (abs_pos.mpr hv.ne)).2
      (by rw [abs_of_neg hp.2.1,abs_of_neg hv]; exact neg_le_neg hp.2.2.1)
  have hLog : 0 ≤ 1+Real.log |p.1/p.2| := by linarith only [Real.log_nonneg hX]
  have hcase : c = c0 ∨ c = -c0 := by
    change c^2 = q at hc
    have hh : (c-c0)*(c+c0) = 0 := by nlinarith only [hc,hc0]
    rcases mul_eq_zero.mp hh with hh | hh
    · left; linarith only [hh]
    · right; linarith only [hh]
  rcases hcase with hh | hh
  · subst c
    have H := Hp uIn huIn (hcut.trans (min_le_left _ _)) O r phi hs hd p hp
    refine ⟨H.1.trans ?_,H.2.1.trans ?_,H.2.2.1.trans ?_,
      H.2.2.2.1.trans ?_,H.2.2.2.2.trans ?_⟩
    all_goals
      dsimp only [C]
      gcongr
      exact le_max_left _ _
  · subst c
    have H := Hm uIn huIn (hcut.trans (min_le_right _ _)) O r phi hs hd p hp
    refine ⟨H.1.trans ?_,H.2.1.trans ?_,H.2.2.1.trans ?_,
      H.2.2.2.1.trans ?_,H.2.2.2.2.trans ?_⟩
    all_goals
      dsimp only [C]
      gcongr
      exact le_max_right _ _

end CriticalCollapse.RiEps

module

public import CriticalCollapse.Proofs.RiEps.BackgroundDmissRegistered

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull Ri211 Riabc272

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.1, both D-MISS rows):
unconditional registered estimate for the background scalar remainder.
The common coefficient and cone cutoff depend only on n and Lambda and
precede both signs of c, the cone and the primitive C3 solution. Both rows hold at every background point, including the centre.
This is the background conjunction, not the six-row RIE-DU conclusion. -/
theorem background_tilde_highU_campaign {n : ℕ} {Lambda : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0) :
    ∃ U0 ∈ Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      ∀ uIn < (0 : ℝ), |uIn| ≤ U0 → ∀ O r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Lambda
        (regionK (c^2) ((4 : ℝ)^(zC c-1)*|Lambda|^(1/c^2)) uIn) O r phi →
      HasCenterData (regionK (c^2) ((4 : ℝ)^(zC c-1)*|Lambda|^(1/c^2)) uIn)
        (phiCenterLog c) O r phi →
      let D := regionK (c^2) ((4 : ℝ)^(zC c-1)*|Lambda|^(1/c^2)) uIn
      ∀ p ∈ D,
      |partialU D (partialU D (fun q => phi q-GarfExact.phi c q)) p| ≤
        C/|p.1|^2*|p.1/p.2|^(1/2 : ℝ) ∧
      |partialU D (partialU D (partialV D (fun q => phi q-GarfExact.phi c q))) p| ≤
        C/|p.1|^2/|p.2| *|p.1/p.2|^(1/2 : ℝ) := by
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
  obtain ⟨Up,hUp,Cp,hCp,Hp⟩ := background_tilde_highU_registered hn hLambda (hparam c0 hc0)
  obtain ⟨Um,hUm,Cm,hCm,Hm⟩ := background_tilde_highU_registered hn hLambda
    (hparam (-c0) (by simpa only [neg_sq] using hc0))
  let U0 := min Up Um
  let C := max Cp Cm
  refine ⟨U0,⟨lt_min hUp.1 hUm.1,(min_le_left _ _).trans hUp.2⟩,
    C,hCp.trans_le (le_max_left _ _),?_⟩
  intro c hc uIn huIn hcut O r phi hs hd D p hp
  have hcase : c = c0 ∨ c = -c0 := by
    change c^2 = q at hc
    have hh : (c-c0)*(c+c0) = 0 := by nlinarith only [hc,hc0]
    rcases mul_eq_zero.mp hh with hh | hh
    · left; linarith only [hh]
    · right; linarith only [hh]
  rcases hcase with hh | hh
  · subst c
    have H := Hp uIn huIn (hcut.trans (min_le_left _ _)) O r phi hs hd p hp
    exact ⟨H.1.trans (by dsimp [C]; gcongr; exact le_max_left _ _),
      H.2.trans (by dsimp [C]; gcongr; exact le_max_left _ _)⟩
  · subst c
    have H := Hm uIn huIn (hcut.trans (min_le_right _ _)) O r phi hs hd p hp
    exact ⟨H.1.trans (by dsimp [C]; gcongr; exact le_max_right _ _),
      H.2.trans (by dsimp [C]; gcongr; exact le_max_right _ _)⟩

end CriticalCollapse.RiEps

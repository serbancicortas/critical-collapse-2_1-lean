module

public import CriticalCollapse.Proofs.RiEps.BackgroundHURows
public import CriticalCollapse.Proofs.RiEps.HigherEpsilonComplete

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData GammaCe Ri211 Riabc272 Rij276 Elem

/-- Enlarge the one coefficient shared by the higher derivative rows. -/
private theorem higherURows_coefficient_mono
    {D : Set (ℝ × ℝ)} {l r f g h : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    {u v X c C0 C : ℝ} (hC : C0 ≤ C) (hu : 0 < u) (hv : 0 < v) (hx : 0 ≤ X)
    (hlog : 0 ≤ 1+Real.log X) (hmin : 0 ≤ min (r p*X^(c^2)) u)
    (hRows :
     |partialU D l p| ≤ C0/u ∧
     |partialU D (partialU D r) p| ≤ C0*min (r p*X^(c^2)) u ∧
     |partialU D (partialU D f) p| ≤ C0/u^2*X^(1/2:ℝ) ∧
     |partialU D (partialU D (partialV D f)) p| ≤ C0/u^3*X^(3/2:ℝ) ∧
     r p*|partialU D (partialU D (partialV D f)) p| ≤ C0/u^2*X^(1/2:ℝ) ∧
     |partialU D (partialU D l) p| ≤ C0/u^2*(1+Real.log X) ∧
     |partialU D (partialU D (partialV D l)) p| ≤ C0/(u^2*v) ∧
     |partialU D (partialU D (partialU D r)) p| ≤ C0*(1+Real.log X) ∧
     |partialU D (partialU D (partialU D (partialV D r))) p| ≤ C0*X^(c^2)/u*(1+Real.log X) ∧
     |partialU D (partialU D (partialV D (partialV D r))) p| ≤ C0*X^(c^2)/v ∧
     |partialU D (partialV D (partialV D (partialV D r))) p| ≤ C0*X^(c^2+1)/v ∧
     |partialU D (partialU D (partialU D f)) p| ≤ C0/u^3*X^(3/2:ℝ) ∧
     |partialU D (partialU D (partialU D l)) p| ≤ C0/u^3*X ∧
     |partialU D (partialU D (partialU D (partialU D r))) p| ≤ C0/u^3*X^(3/2:ℝ) ∧
     |partialU D h p| ≤ C0/u ∧
     |partialU D (partialU D h) p| ≤ C0/u^2*(1+Real.log X) ∧
     |partialU D (partialU D (partialU D h)) p| ≤ C0/u^3*X ∧
     |partialU D (partialV D h) p| ≤ C0/(u*v) ∧
     |partialU D g p| ≤ C0*X^(c^2)/u ∧
     |partialU D (partialU D g) p| ≤ C0*X^(c^2)/u^2*(1+Real.log X) ∧
     |partialU D (partialU D (partialU D g)) p| ≤ C0*X^(c^2)/u^3*X ∧
     |partialU D (partialU D (partialV D g)) p| ≤ C0*X^(c^2)/(u^2*v)*X
     ∧ |partialV D (partialV D (partialV D (partialV D r))) p| ≤ C0/v^3) :
     |partialU D l p| ≤ C/u ∧
     |partialU D (partialU D r) p| ≤ C*min (r p*X^(c^2)) u ∧
     |partialU D (partialU D f) p| ≤ C/u^2*X^(1/2:ℝ) ∧
     |partialU D (partialU D (partialV D f)) p| ≤ C/u^3*X^(3/2:ℝ) ∧
     r p*|partialU D (partialU D (partialV D f)) p| ≤ C/u^2*X^(1/2:ℝ) ∧
     |partialU D (partialU D l) p| ≤ C/u^2*(1+Real.log X) ∧
     |partialU D (partialU D (partialV D l)) p| ≤ C/(u^2*v) ∧
     |partialU D (partialU D (partialU D r)) p| ≤ C*(1+Real.log X) ∧
     |partialU D (partialU D (partialU D (partialV D r))) p| ≤ C*X^(c^2)/u*(1+Real.log X) ∧
     |partialU D (partialU D (partialV D (partialV D r))) p| ≤ C*X^(c^2)/v ∧
     |partialU D (partialV D (partialV D (partialV D r))) p| ≤ C*X^(c^2+1)/v ∧
     |partialU D (partialU D (partialU D f)) p| ≤ C/u^3*X^(3/2:ℝ) ∧
     |partialU D (partialU D (partialU D l)) p| ≤ C/u^3*X ∧
     |partialU D (partialU D (partialU D (partialU D r))) p| ≤ C/u^3*X^(3/2:ℝ) ∧
     |partialU D h p| ≤ C/u ∧
     |partialU D (partialU D h) p| ≤ C/u^2*(1+Real.log X) ∧
     |partialU D (partialU D (partialU D h)) p| ≤ C/u^3*X ∧
     |partialU D (partialV D h) p| ≤ C/(u*v) ∧
     |partialU D g p| ≤ C*X^(c^2)/u ∧
     |partialU D (partialU D g) p| ≤ C*X^(c^2)/u^2*(1+Real.log X) ∧
     |partialU D (partialU D (partialU D g)) p| ≤ C*X^(c^2)/u^3*X ∧
     |partialU D (partialU D (partialV D g)) p| ≤ C*X^(c^2)/(u^2*v)*X
     ∧ |partialV D (partialV D (partialV D (partialV D r))) p| ≤ C/v^3 := by
  obtain ⟨h1,h2,h3,h4,h4r,h5,h5v,h6,h6v,h6vv,h6vvv,h7,h8,h9,
    h10a,h10b,h10c,h10d,h11a,h11b,h11c,h11d,hv4⟩ := hRows
  exact ⟨h1.trans (by gcongr),h2.trans (by gcongr),h3.trans (by gcongr),h4.trans (by gcongr),
    h4r.trans (by gcongr),h5.trans (by gcongr),h5v.trans (by gcongr),h6.trans (by gcongr),
    h6v.trans (by gcongr),h6vv.trans (by gcongr),h6vvv.trans (by gcongr),h7.trans (by gcongr),
    h8.trans (by gcongr),h9.trans (by gcongr),h10a.trans (by gcongr),h10b.trans (by gcongr),
    h10c.trans (by gcongr),h10d.trans (by gcongr),h11a.trans (by gcongr),h11b.trans (by gcongr),
    h11c.trans (by gcongr),h11d.trans (by gcongr),hv4.trans (by gcongr)⟩

/-- Graph node RIE-HU (RIEOPEN-CLOSE §1.4, §§3.1–3.9, and the
reviewed pure outgoing completion): U1–U11 and the fourth outgoing
radius estimate on the enlarged background and the prescribed epsilon
development, with a common coefficient and distinct cone thresholds. -/
theorem rieHU_source {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    ∃ C > 0, ∃ uBG ∈ Ioc (0:ℝ) 1, ∃ uA > 0,
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      (∀ uIn ∈ Ico (-uBG) (0:ℝ), ∀ O r f : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 L (regionK (c^2) ((4:ℝ)^(zC c-1)*|L|^(1/c^2)) uIn) O r f →
      HasCenterData (regionK (c^2) ((4:ℝ)^(zC c-1)*|L|^(1/c^2)) uIn) (phiCenterLog c) O r f →
      let D := regionK (c^2) ((4:ℝ)^(zC c-1)*|L|^(1/c^2)) uIn
      let l := fun q => Real.log (O q)
      let g := fun q => O q/partialV D r q
      let h := fun q => Real.log (g q)
      ∀ p ∈ D,
        let u := |p.1|
        let v := |p.2|
        let X := |p.1/p.2|
        |partialU D l p| ≤ C/u ∧
        |partialU D (partialU D r) p| ≤ C*min (r p*X^(c^2)) u ∧
        |partialU D (partialU D f) p| ≤ C/u^2*X^(1/2:ℝ) ∧
        |partialU D (partialU D (partialV D f)) p| ≤ C/u^3*X^(3/2:ℝ) ∧
        r p*|partialU D (partialU D (partialV D f)) p| ≤ C/u^2*X^(1/2:ℝ) ∧
        |partialU D (partialU D l) p| ≤ C/u^2*(1+Real.log X) ∧
        |partialU D (partialU D (partialV D l)) p| ≤ C/(u^2*v) ∧
        |partialU D (partialU D (partialU D r)) p| ≤ C*(1+Real.log X) ∧
        |partialU D (partialU D (partialU D (partialV D r))) p| ≤ C*X^(c^2)/u*(1+Real.log X) ∧
        |partialU D (partialU D (partialV D (partialV D r))) p| ≤ C*X^(c^2)/v ∧
        |partialU D (partialV D (partialV D (partialV D r))) p| ≤ C*X^(c^2+1)/v ∧
        |partialU D (partialU D (partialU D f)) p| ≤ C/u^3*X^(3/2:ℝ) ∧
        |partialU D (partialU D (partialU D l)) p| ≤ C/u^3*X ∧
        |partialU D (partialU D (partialU D (partialU D r))) p| ≤ C/u^3*X^(3/2:ℝ) ∧
        |partialU D h p| ≤ C/u ∧
        |partialU D (partialU D h) p| ≤ C/u^2*(1+Real.log X) ∧
        |partialU D (partialU D (partialU D h)) p| ≤ C/u^3*X ∧
        |partialU D (partialV D h) p| ≤ C/(u*v) ∧
        |partialU D g p| ≤ C*X^(c^2)/u ∧
        |partialU D (partialU D g) p| ≤ C*X^(c^2)/u^2*(1+Real.log X) ∧
        |partialU D (partialU D (partialU D g)) p| ≤ C*X^(c^2)/u^3*X ∧
        |partialU D (partialU D (partialV D g)) p| ≤ C*X^(c^2)/(u^2*v)*X
        ∧ |partialV D (partialV D (partialV D (partialV D r))) p| ≤ C/v^3) ∧
      (∀ uIn ∈ Ico (-uA) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min (1/16) (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let l := fun q => Real.log (S.OmegaEpsSq q)
      let r := S.radiusEps
      let f := S.phiEps
      let g := fun q => S.OmegaEpsSq q/partialV D r q
      let h := fun q => Real.log (g q)
      ∀ p ∈ D,
        let u := |p.1|
        let v := |p.2|
        let X := |p.1/p.2|
        |partialU D l p| ≤ C/u ∧
        |partialU D (partialU D r) p| ≤ C*min (r p*X^(c^2)) u ∧
        |partialU D (partialU D f) p| ≤ C/u^2*X^(1/2:ℝ) ∧
        |partialU D (partialU D (partialV D f)) p| ≤ C/u^3*X^(3/2:ℝ) ∧
        r p*|partialU D (partialU D (partialV D f)) p| ≤ C/u^2*X^(1/2:ℝ) ∧
        |partialU D (partialU D l) p| ≤ C/u^2*(1+Real.log X) ∧
        |partialU D (partialU D (partialV D l)) p| ≤ C/(u^2*v) ∧
        |partialU D (partialU D (partialU D r)) p| ≤ C*(1+Real.log X) ∧
        |partialU D (partialU D (partialU D (partialV D r))) p| ≤ C*X^(c^2)/u*(1+Real.log X) ∧
        |partialU D (partialU D (partialV D (partialV D r))) p| ≤ C*X^(c^2)/v ∧
        |partialU D (partialV D (partialV D (partialV D r))) p| ≤ C*X^(c^2+1)/v ∧
        |partialU D (partialU D (partialU D f)) p| ≤ C/u^3*X^(3/2:ℝ) ∧
        |partialU D (partialU D (partialU D l)) p| ≤ C/u^3*X ∧
        |partialU D (partialU D (partialU D (partialU D r))) p| ≤ C/u^3*X^(3/2:ℝ) ∧
        |partialU D h p| ≤ C/u ∧
        |partialU D (partialU D h) p| ≤ C/u^2*(1+Real.log X) ∧
        |partialU D (partialU D (partialU D h)) p| ≤ C/u^3*X ∧
        |partialU D (partialV D h) p| ≤ C/(u*v) ∧
        |partialU D g p| ≤ C*X^(c^2)/u ∧
        |partialU D (partialU D g) p| ≤ C*X^(c^2)/u^2*(1+Real.log X) ∧
        |partialU D (partialU D (partialU D g)) p| ≤ C*X^(c^2)/u^3*X ∧
        |partialU D (partialU D (partialV D g)) p| ≤ C*X^(c^2)/(u^2*v)*X
        ∧ |partialV D (partialV D (partialV D (partialV D r))) p| ≤ C/v^3) := by
  let q : ℝ := (2*(n : ℝ)-1)/(2*(n : ℝ))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := div_pos (by linarith only [hn4]) (by positivity)
  let c0 := Real.sqrt q
  have hc0 : c0^2 = q := Real.sq_sqrt hq.le
  have hparam (d : ℝ) (hd : d^2 = q) :
      (d^2,(4 : ℝ)^(zC d-1)*|L|^(1/d^2)) ∈ campaignParameters n L := by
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
  obtain ⟨Up,hUp,Cp,hCp,Hp⟩ := background_HU_rows_registered hn hL (hparam c0 hc0)
  obtain ⟨Um,hUm,Cm,hCm,Hm⟩ := background_HU_rows_registered hn hL
    (hparam (-c0) (by simpa only [neg_sq] using hc0))
  obtain ⟨Ce,hCe,uA,huA,HE⟩ := rieHU_epsilonRows_withPureV_onSource hn hL heta
  let C := Cp+Cm+Ce
  let uBG := min Up Um
  have hCpC : Cp ≤ C := by dsimp [C]; linarith only [hCm,hCe]
  have hCmC : Cm ≤ C := by dsimp [C]; linarith only [hCp,hCe]
  have hCeC : Ce ≤ C := by dsimp [C]; linarith only [hCp,hCm]
  refine ⟨C,by dsimp [C]; positivity,uBG,⟨lt_min hUp.1 hUm.1,(min_le_left _ _).trans hUp.2⟩,uA,huA,?_⟩
  intro c hc
  constructor
  · intro uIn hu O r f hs hd D l g h p hp u v X
    have hK : 0 < (4:ℝ)^(zC c-1)*|L|^(1/c^2) :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hL.ne) _)
    have hD0 : D ⊆ GarfExact.D0 := regionK_subset_D0 hK
    have hu0 : 0 < u := abs_pos.mpr hp.2.1.ne
    have hv0 : 0 < v := abs_pos.mpr (hD0 hp).2.ne
    have hx : 1 ≤ X := by
      dsimp [X]
      rw [abs_div,one_le_div (show 0 < |p.2| from hv0),abs_of_neg hp.2.1,abs_of_neg (hD0 hp).2]
      exact neg_le_neg hp.2.2.1
    have hx0 : 0 ≤ X := zero_le_one.trans hx
    have hlog : 0 ≤ 1+Real.log X := by linarith only [Real.log_nonneg hx]
    have hmin : 0 ≤ min (r p*X^(c^2)) u := le_min (mul_nonneg (hd.1 p hp).1 (by positivity)) hu0.le
    have hcut : |uIn| ≤ uBG := by rw [abs_of_neg hu.2]; linarith only [hu.1]
    have hCases : c = c0 ∨ c = -c0 := by
      change c^2 = q at hc
      have hh : (c-c0)*(c+c0) = 0 := by nlinarith only [hc,hc0]
      rcases mul_eq_zero.mp hh with hh | hh
      · left; linarith only [hh]
      · right; linarith only [hh]
    rcases hCases with rfl | rfl
    · exact higherURows_coefficient_mono hCpC hu0 hv0 hx0 hlog hmin
        (Hp uIn hu.2 (hcut.trans (min_le_left _ _)) O r f hs hd p hp)
    · exact higherURows_coefficient_mono hCmC hu0 hv0 hx0 hlog hmin
        (Hm uIn hu.2 (hcut.trans (min_le_right _ _)) O r f hs hd p hp)
  · intro uIn hu eps heps S hDB hDE hdB hdE D l r f g h p hp u v X
    have hRG : p ∈ regionIEps uIn (uEps eps) c L eps := hDE ▸ hp
    have hUp := hRG.2.1.trans_lt (uEps_neg heps.1)
    obtain ⟨hc0,_⟩ := RrChainA.rrP_sourceParameterBounds hn hc
    have hce : cEps c eps ≠ 0 := mul_ne_zero
      (by linarith only [heps.2.trans_le (min_le_left (1/16:ℝ) (eps1 uIn))])
      (sq_pos_iff.mp (by linarith only [hc0]))
    have hVp := hRG.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce hUp)
    have hu0 : 0 < u := abs_pos.mpr hUp.ne
    have hv0 : 0 < v := abs_pos.mpr hVp.ne
    have hx : 1 ≤ X := by
      dsimp [X]
      rw [abs_div,one_le_div (show 0 < |p.2| from hv0),abs_of_neg hUp,abs_of_neg hVp]
      exact neg_le_neg hRG.2.2.1
    have hx0 : 0 ≤ X := zero_le_one.trans hx
    have hlog : 0 ≤ 1+Real.log X := by linarith only [Real.log_nonneg hx]
    have hmin : 0 ≤ min (r p*X^(c^2)) u := le_min (mul_nonneg (hdE.1 p hp).1 (by positivity)) hu0.le
    exact higherURows_coefficient_mono hCeC hu0 hv0 hx0 hlog hmin
      (HE c hc uIn hu eps heps S hDB hDE hdB hdE p hp)

end CriticalCollapse.RiEps

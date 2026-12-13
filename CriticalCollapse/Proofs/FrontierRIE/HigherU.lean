module

public import CriticalCollapse.Proofs.RiEps.HigherSourceClosed
public import CriticalCollapse.Proofs.FrontierSeam.BondiC3

@[expose] public section
namespace CriticalCollapse.FrontierRIE
open Set DoubleNull NCData GammaCe Ri211 RiEps Elem Rij276

/-- Graph node RIE-OPEN-HIGHER-U (RIEOPEN-CLOSE §1.4 and its review):
U1–U11 and the pure outgoing fourth-radius bound on both Region I
domains, together with classical Bondi C³ regularity and every frame
and coordinate bound on the same intrinsic epsilon development. -/
theorem rieOpenHigherU {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    ∃ C > 0, ∃ uBG ∈ Ioc (0:ℝ) 1, ∃ uA > 0, ∃ epsRR > 0,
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
      ∀ eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn)),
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
      (∀ p ∈ D,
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
      let chart := Defs170.bondiCoordinates S.radiusEps
      let BE := chart '' D
      let inv := Function.invFunOn chart D
      let phiB := fun q => S.phiEps (inv q)
      let gammaB := fun q => S.OmegaEpsSq (inv q)/partialV D S.radiusEps (inv q)
      let barB := fun q => -2*partialU D S.radiusEps (inv q)
      let N := fun f q => BondiConv2.bondiN BE (barB q) f q
      (∀ f ∈ ({phiB,gammaB,barB} : Set (ℝ × ℝ → ℝ)), ContDiffOn ℝ 3 f BE) ∧
      (∀ p ∈ D,
        |partialV BE (partialV BE (N gammaB)) (chart p)| ≤
          C*|p.1/p.2|^(c^2)/(|p.1| * |p.2|^2) ∧
        |partialV BE (partialV BE (N barB)) (chart p)| ≤ C*|p.1/p.2|^(c^2)/|p.2| ∧
        ∀ f ∈ ({phiB,gammaB,barB} : Set (ℝ × ℝ → ℝ)),
        ∀ a j : ℕ, a+j ≤ 3 →
          |((partialV BE)^[a] (N^[j] f)) (chart p)| ≤
            C*|p.1|^(-9:ℝ)*|p.1/p.2|^(3*c^2+9) ∧
          |((partialV BE)^[a] ((partialU BE)^[j] f)) (chart p)| ≤
            C*|p.1|^(-9:ℝ)*|p.1/p.2|^(3*c^2+9))) := by
  let eta : ℝ := 1/2
  have heta : eta ∈ Ioc 0 1 := by norm_num [eta]
  obtain ⟨H,hH,uBG,huBG,uH,huH,HH⟩ := rieHU_source hn hL heta
  obtain ⟨B,hB,uB,huB,HB⟩ := FrontierSeam.rieBCU hn hL
  let C := max H B
  have hHC : H ≤ C := le_max_left _ _
  have hBC : B ≤ C := le_max_right _ _
  let e := min (1/16 : ℝ) (1/(16*(1+|Real.log |L|/Real.log 4|)))
  refine ⟨C,hH.trans_le hHC,uBG,huBG,min uH uB,lt_min huH huB,e,by dsimp [e]; positivity,?_⟩
  intro c hc
  have rows {r : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
      (huv : p.1 ≤ p.2) (hv : p.2 < 0) (hr : 0 ≤ r p) :
      0 < |p.1| ∧ 0 < |p.2| ∧ 0 ≤ |p.1/p.2| ∧
      0 ≤ 1 + Real.log |p.1/p.2| ∧ 0 ≤ min (r p * |p.1/p.2|^(c^2)) |p.1| := by
    have hu := huv.trans_lt hv
    have hX : 1 ≤ |p.1/p.2| := by
      rw [abs_div,one_le_div (abs_pos.mpr hv.ne),abs_of_neg hu,abs_of_neg hv]
      exact neg_le_neg huv
    exact ⟨abs_pos.mpr hu.ne,abs_pos.mpr hv.ne,abs_nonneg _,
      add_nonneg zero_le_one (Real.log_nonneg hX),le_min (by positivity) (abs_nonneg _)⟩
  constructor
  · intro uIn hu O r f hs hd D l g h p hp u v X
    have hK : 0 < (4:ℝ)^(zC c-1)*|L|^(1/c^2) :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hL.ne) _)
    have hp0 := regionK_subset_D0 hK hp
    obtain ⟨hu0,hv0,hX,hlog,hmin⟩ := rows hp0.1 hp0.2 (hd.1 p hp).1
    obtain ⟨h1,h2,h3,h4,h4r,h5,h5v,h6,h6v,h6vv,h6vvv,h7,h8,h9,
      h10a,h10b,h10c,h10d,h11a,h11b,h11c,h11d,hv4⟩ := (HH c hc).1 uIn hu O r f hs hd p hp
    dsimp only [u,v,X]
    repeat' first | apply And.intro | (apply le_trans (by assumption); gcongr)
  · intro uIn hu eps he S hDB hDE hdB hdE D l r f g h
    have hu₁ : uIn ∈ Ico (-uH) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
    have hu₂ : uIn ∈ Ico (-uB) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩
    have he' : eps ∈ Ioo 0 (min (1/16) (eps1 uIn)) :=
      ⟨he.1,he.2.trans_le (min_le_min (min_le_left _ _) le_rfl)⟩
    constructor
    · intro p hp u v X
      have hRG : p ∈ regionIEps uIn (uEps eps) c L eps := hDE ▸ hp
      have hUp := hRG.2.1.trans_lt (uEps_neg he.1)
      obtain ⟨hc0,_⟩ := RrChainA.rrP_sourceParameterBounds hn hc
      have hce : cEps c eps ≠ 0 := mul_ne_zero
        (by linarith only [he'.2.trans_le (min_le_left (1/16:ℝ) (eps1 uIn))])
        (sq_pos_iff.mp (by linarith only [hc0]))
      have hVp := hRG.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce hUp)
      obtain ⟨hu0,hv0,hX,hlog,hmin⟩ := rows hRG.2.2.1 hVp (hdE.1 p hp).1
      obtain ⟨h1,h2,h3,h4,h4r,h5,h5v,h6,h6v,h6vv,h6vvv,h7,h8,h9,
        h10a,h10b,h10c,h10d,h11a,h11b,h11c,h11d,hv4⟩ :=
          (HH c hc).2 uIn hu₁ eps he' S hDB hDE hdB hdE p hp
      dsimp only [u,v,X]
      repeat' first | apply And.intro | (apply le_trans (by assumption); gcongr)
    · intro chart BE inv phiB gammaB barB N
      obtain ⟨hSmooth,hFrame⟩ := HB c hc uIn hu₂ eps he' S hDB hDE hdB hdE
      refine ⟨hSmooth,?_⟩
      intro p hp
      obtain ⟨hGamma,hBar,hAll⟩ := hFrame p hp
      refine ⟨hGamma.trans (by gcongr),hBar.trans (by gcongr),?_⟩
      intro F hF a j haj
      exact ⟨(hAll F hF a j haj).1.trans (by gcongr),(hAll F hF a j haj).2.trans (by gcongr)⟩

end CriticalCollapse.FrontierRIE

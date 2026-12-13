module

public import CriticalCollapse.Proofs.RiEps.BondiRestricted
public import CriticalCollapse.Proofs.RiEps.EpsilonRadiusLower

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BC3 (RIEPS-CLOSE §§5.2–5.3): combine the
restricted Bondi estimates and BC3-in on the prescribed epsilon
solution. The lower outgoing radius bound follows from the source
equations and data. The intrinsic outgoing scalar and higher radius
rows are the inputs to this conversion. -/
theorem rieBC3_restricted_from_sourceData {n : ℕ} {Lambda B : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0) (hB : 0 ≤ B) :
    ∃ uA ∈ Ioc (0 : ℝ) (1/2),
    ∀ uIn ∈ Ico (-uA) (0 : ℝ), ∃ Cin > 0,
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ eps ∈ Ioo (0 : ℝ) (min (1/16) (Elem.eps1 uIn)),
    let D := NCData.regionIEps uIn (Elem.uEps eps) c Lambda eps
    ∀ S : GammaCe.NonCollapsingSolutionData (Elem.uEps eps)
      (NCData.vCurveEps c Lambda eps (Elem.uEps eps)) eps Lambda,
    S.domain = Ri211.regionK (c^2) ((4 : ℝ)^(zC c-1)*|Lambda|^(1/c^2)) uIn →
    S.domainEps = D →
    HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
    HasCenterData S.domainEps (phiCenterLog (NCData.cEps c eps))
      S.OmegaEpsSq S.radiusEps S.phiEps →
    let O := S.OmegaEpsSq
    let r := S.radiusEps
    let phi := S.phiEps
    (∀ q ∈ D,
      |partialV D phi q| ≤ B*(|q.1|^(-(1:ℝ)/2)*|q.2|^(-(1:ℝ)/2)) ∧
      |partialV D (partialV D phi) q| ≤ B*(|q.1|^(-(1:ℝ)/2)*|q.2|^(-(3:ℝ)/2)) ∧
      |partialV D (partialV D (partialV D phi)) q| ≤
        B*(|q.1|^(-(1:ℝ)/2)*|q.2|^(-(5:ℝ)/2)) ∧
      |partialV D (partialV D r) q| ≤ B / |q.2| ∧
      |partialV D (partialV D (partialV D r)) q| ≤ B / |q.2|^2) →
    let g := fun q => O q / partialV D r q
    let bar := fun q => -2 * partialU D r q
    let chart := Gt36.bondiMap r
    let BE := chart '' D
    let inv := Function.invFunOn chart D
    let barB := fun q => bar (inv q)
    let phiB := fun q => phi (inv q)
    let nf := fun q => BondiConv2.bondiN BE (barB q) phiB q
    (∀ p ∈ D,
      (∀ f ∈ ({phi,g,bar} : Set (ℝ × ℝ → ℝ)),
        let F := fun q => f (inv q)
        let p1 := partialV D r p
        let p2 := partialV D (partialV D r) p
        let p3 := partialV D (partialV D (partialV D r)) p
        let f1 := partialV D f p
        let f2 := partialV D (partialV D f) p
        let f3 := partialV D (partialV D (partialV D f)) p
        F (chart p) = f p ∧
        partialV BE F (chart p) = f1 / p1 ∧
        partialV BE (partialV BE F) (chart p) = f2/p1^2-p2*f1/p1^3 ∧
        partialV BE (partialV BE (partialV BE F)) (chart p) =
          f3/p1^3-3*p2*f2/p1^4-p3*f1/p1^4+3*p2^2*f1/p1^5 ∧
        |partialV BE F (chart p)| ≤ 4*|f1| ∧
        |partialV BE (partialV BE F) (chart p)| ≤ 16*|f2|+64*|p2| *|f1| ∧
        |partialV BE (partialV BE (partialV BE F)) (chart p)| ≤
          64*|f3|+768*|p2| *|f2|+256*|p3| *|f1|+3072*|p2|^2*|f1| ∧
        (∀ M w : ℝ, 0 ≤ M → 0 ≤ w →
          |f1| ≤ M*w / |p.2| → |f2| ≤ M*w / |p.2|^2 → |f3| ≤ M*w / |p.2|^3 →
          |partialV BE F (chart p)| ≤ 4*M*w / |p.2| ∧
          |partialV BE (partialV BE F) (chart p)| ≤ (16+64*B)*M*w / |p.2|^2 ∧
          |partialV BE (partialV BE (partialV BE F)) (chart p)| ≤
            (64+1024*B+3072*B^2)*M*w / |p.2|^3)) ∧
      nf (chart p) = partialU D phi p ∧
      partialV BE nf (chart p) = partialV D (partialU D phi) p / partialV D r p ∧
      partialV BE (partialV BE nf) (chart p) =
        partialV D (partialV D (partialU D phi)) p/(partialV D r p)^2-
        partialV D (partialV D r) p*partialV D (partialU D phi) p/(partialV D r p)^3 ∧
      |partialV BE nf (chart p)| ≤ 4*|partialV D (partialU D phi) p| ∧
      |partialV BE (partialV BE nf) (chart p)| ≤
        16*|partialV D (partialV D (partialU D phi)) p|+
        64*|partialV D (partialV D r) p| *|partialV D (partialU D phi) p| ∧
      partialV BE barB (chart p) = -Lambda*g p*r p ) ∧
    (∀ p ∈ D, p.1 = uIn → ∀ k : ℕ, k ≤ 3 →
      |((partialV BE)^[k]) phiB (chart p)| ≤ Cin) := by
  obtain ⟨uA,huA,H⟩ := rieBC3_restricted_from_intrinsicRows hn hLambda hB
  refine ⟨uA,huA,?_⟩
  intro uIn huIn
  obtain ⟨Cin,hCin,Hin⟩ := H uIn huIn
  refine ⟨Cin,hCin,?_⟩
  intro c hc eps heps D S hdomB hdomE hdB hdE O r phi hrows
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc0 : 0 < c^2 := by rw [hc]; exact div_pos (by linarith only [hn4]) (by positivity)
  have hcne : c ≠ 0 := fun hz => by simp [hz] at hc0
  have he16 : eps ≤ 1/16 := (heps.2.trans_le (min_le_left _ _)).le
  have hce : NCData.cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16]) hcne
  have hK : 0 < (4 : ℝ)^(zC c-1)*|Lambda|^(1/c^2) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hLambda.ne) _)
  have hdomEq : S.domainEps = NCData.regionIEps uIn (Elem.uEps eps) c Lambda eps := hdomE
  have hLower := epsilon_radiusLower_from_sourceData hLambda.le hK hce (Elem.uEps_neg heps.1)
    S hdomB hdomEq rfl hdB hdE
  rw [hdomEq] at hLower
  have hs := S.solutionEps
  rw [hdomEq] at hs hdE
  exact Hin c hc eps heps O r phi hs hdE
    (fun p hp => (by norm_num : (1 : ℝ)/4 ≤ 1/2).trans (hLower p hp).1) hrows

end CriticalCollapse.RiEps

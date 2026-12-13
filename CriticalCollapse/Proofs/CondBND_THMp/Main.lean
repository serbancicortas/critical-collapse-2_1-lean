module

public import CriticalCollapse.Proofs.Skel.BND_THMp
public import CriticalCollapse.Proofs.Skel.BN_05e
public import CriticalCollapse.Proofs.Skel.BN_10
public import CriticalCollapse.Proofs.CondBND_THMp.BackgroundChart
public import CriticalCollapse.Proofs.CondBND_THMp.Sequence
public import CriticalCollapse.Proofs.BnChainE.ParameterClosure

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology BnChainA BnChainB BnChainE Bnc181 Elem

set_option autoImplicit false

/-- Stability of the prescribed backward members at each positive parameter.
The target already supplies the pointwise strict radius margin used in the
comparison. -/
theorem BND_THMp_of_skel (h_BN_05e : Skel.BN_05e) (h_BN_10 : Skel.BN_10) :
    Skel.BND_THMp := by
  clear h_BN_05e h_BN_10
  unfold Skel.BND_THMp
  intro n hn Λ hΛ CE hCE a ha V₀ hV₀ V₆ hV₆ Ωbg rbg φbg c κ κ₁ VSharp rIn Dbg hrIn
    hbg hslope K Ω r φ T cut X D ε₁ hε₁ hmember ε₀ hε₀ d
  let εa := ε₀/2
  let εb := (ε₀+ε₁)/2
  have hεa : 0 < εa := half_pos hε₀.1
  have ha₀ : εa < ε₀ := half_lt_self hε₀.1
  have h₀b : ε₀ < εb := by dsimp [εb]; linarith [hε₀.2]
  have hb₁ : εb < ε₁ := by dsimp [εb]; linarith [hε₀.2]
  have hb : εb ∈ Ioo 0 ε₁ := ⟨hε₀.1.trans h₀b,hb₁⟩
  have hsub : Ioo εa εb ⊆ Ioo 0 ε₁ :=
    fun _ h => ⟨hεa.trans h.1,h.2.trans hb₁⟩
  let ν := uEps εa / 2
  have hν : ν ∈ Ioo (uEps εa) 0 := by
    constructor <;> dsimp [ν] <;> linarith only [uEps_neg hεa]
  have hleft : a < uEps εb := (hmember εb hb).1
  obtain ⟨D',Ωb,rb,φb,hsol,hslope',hgeom,Ω',r',φ',hB⟩ :=
    bndThmp_common_prescribed_family hn hΛ hV₀ hrIn hεa (ha₀.trans h₀b) hν hleft
      (K := K) (cut := cut) (X := X)
      hbg hslope (fun ε he => by
        obtain ⟨hat,hcut,hX,hK,hs,htop,hc,hm⟩ := hmember ε (hsub he)
        refine ⟨hcut,hX,hK,hs,htop,?_,hm⟩
        intro u hu
        have hp : (u,u) ∈ D ε ∩ centerLine :=
          ⟨⟨hu.1,hu.2,le_rfl,hu.2.trans hX.le⟩,rfl⟩
        obtain ⟨hr,hΩ,hv,_,hφ⟩ := hc (u,u) hp
        exact ⟨hr,hΩ,hv,hφ⟩)
  let H := bnc01CommonCoordinate n ν
  let Y := H ∘ cut
  let l := (εa+ε₀)/2
  let b := (εb+ε₀)/2
  have hla : εa < l := by dsimp [l]; linarith
  have hl₀ : l < ε₀ := by dsimp [l]; linarith
  have h₀bb : ε₀ < b := by dsimp [b]; linarith
  have hbb : b < εb := by dsimp [b]; linarith
  have hJ : Icc l b ⊆ Ioo εa εb := fun _ h => ⟨hla.trans_le h.1,h.2.trans_lt hbb⟩
  have h₀ : ε₀ ∈ Icc l b := ⟨hl₀.le,h₀bb.le⟩
  apply bndThmp_parameter_closure ⟨hl₀,h₀bb⟩
  intro εn hen hlim
  have hU : uEps l < H 0 :=
    (hgeom l (hJ ⟨le_rfl,(hl₀.trans h₀bb).le⟩)).2.1
  have hat : a < uEps b :=
    (hgeom b (hJ ⟨(hl₀.trans h₀bb).le,le_rfl⟩)).1
  have hlim' := bndThmp_common_chart_sequence (q := c) (Y := Y) (U := H 0) (B := H V₀)
    hΛ hrIn (hεa.trans hla) (hl₀.trans h₀bb) h₀ hen hlim hat hU hsol hslope'
    (fun ε he => (hgeom ε (hJ he)).2.2)
    (fun ε he => by
      obtain ⟨hs,hp,hc,ht,hr,_⟩ := hB ε (hJ he)
      exact ⟨hs,hp,hc,ht,hr⟩)
  refine hlim'.congr (fun k => ?_)
  apply bnc07_ckNorm_congr
  intro x hx
  exact congrArg₂ (· - ·) ((hB (εn k) (hJ (hen k))).2.2.2.2.2 hx)
    ((hB ε₀ (hJ h₀)).2.2.2.2.2 hx)

end CriticalCollapse.Cond

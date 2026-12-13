/-
Formalization of S. Cicortas and I. Rodnianski, "On critical collapse in the
(2+1)-dimensional Einstein-scalar field system".
-/
module

-- Root of the library: every frozen statement of the formalization (the main theorem,
-- the other source results and the source definitions), so that `lake build` builds
-- and checks each sealed statement together with its full proof.
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import CriticalCollapse.Data.FamilyRegularity
public import CriticalCollapse.Main.MainTheoremDoubleNullCentre
public import CriticalCollapse.Model.CenterEndpoint
public import CriticalCollapse.Model.CenterLine
public import CriticalCollapse.Model.CentralSingularBoundary
public import CriticalCollapse.Model.DomainOfDependence
public import CriticalCollapse.Model.FormsSingularity
public import CriticalCollapse.Model.HasSpacelikeOnlySingularity
public import CriticalCollapse.Model.HasTrappedCircle
public import CriticalCollapse.Model.HawkingMass
public import CriticalCollapse.Model.InitialCone
public import CriticalCollapse.Model.IsDevelopment
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Model.IsLocallyNaked
public import CriticalCollapse.Model.IsMaximalDevelopment
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV
public import CriticalCollapse.Model.SingularBoundary
public import CriticalCollapse.Section2.CenterTriangle
public import CriticalCollapse.Section2.HasCenterData
public import CriticalCollapse.Section2.LocalExistenceAtCenter
public import CriticalCollapse.Section3.AlphaC
public import CriticalCollapse.Section3.GarfinkleBounds
public import CriticalCollapse.Section3.GarfinkleDomain
public import CriticalCollapse.Section3.GarfinkleGamma
public import CriticalCollapse.Section3.GarfinkleOmega2
public import CriticalCollapse.Section3.GarfinklePhi
public import CriticalCollapse.Section3.GarfinkleR
public import CriticalCollapse.Section3.GarfinkleSolves
public import CriticalCollapse.Section3.GarfinkleUnique
public import CriticalCollapse.Section3.PhiCenterLog
public import CriticalCollapse.Section3.RegionI
public import CriticalCollapse.Section3.RegionIExistence
public import CriticalCollapse.Section3.ZC
public import CriticalCollapse.Section4.ConeC0Minus
public import CriticalCollapse.Section4.CoordV
public import CriticalCollapse.Section4.CurveC
public import CriticalCollapse.Section4.DvRA
public import CriticalCollapse.Section4.GammaA
public import CriticalCollapse.Section4.HasCurveCData
public import CriticalCollapse.Section4.KappaLN
public import CriticalCollapse.Section4.PhiA
public import CriticalCollapse.Section4.PhiACharacterization
public import CriticalCollapse.Section4.PhiAEstimates
public import CriticalCollapse.Section4.RegionII
public import CriticalCollapse.Section4.RegionIIEnergyEstimate
public import CriticalCollapse.Section4.RegionIIExistence
public import CriticalCollapse.Section4.RegionIIRect
public import CriticalCollapse.Section4.RegionIIV
public import CriticalCollapse.Section4.ThetaA
public import CriticalCollapse.Section4.UCurve
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section5.MainPropositionAuxiliaryExteriorRegion
public import CriticalCollapse.Section5.MainPropositionExteriorRegion
public import CriticalCollapse.Section6.BondiDr1
public import CriticalCollapse.Section6.BondiDr2
public import CriticalCollapse.Section6.BondiDr3
public import CriticalCollapse.Section6.BpRoot
public import CriticalCollapse.Section6.CoordVEpsMap
public import CriticalCollapse.Section6.DVh1
public import CriticalCollapse.Section6.DVh2
public import CriticalCollapse.Section6.DVh3
public import CriticalCollapse.Section6.DVh4
public import CriticalCollapse.Section6.E1Exponent
public import CriticalCollapse.Section6.ExteriorRegionEpsilonProposition
public import CriticalCollapse.Section6.HHatFn
public import CriticalCollapse.Section6.IsSection3to5Background
public import CriticalCollapse.Section6.LapseGamma
public import CriticalCollapse.Section6.LapseGammaBar
public import CriticalCollapse.Section6.MainNoncollapsingProposition
public import CriticalCollapse.Section6.RegionIEpsSet
public import CriticalCollapse.Section6.RegionIEpsilonProposition
public import CriticalCollapse.Section6.RegionIIEpsS1Set
public import CriticalCollapse.Section6.RegionIIEpsilonPart1Proposition
public import CriticalCollapse.Section6.RegionIIEpsilonPart2Proposition
public import CriticalCollapse.Section6.RiDiffWeight
public import CriticalCollapse.Section6.TildeVMap
public import CriticalCollapse.Section6.UEpsVal
public import CriticalCollapse.WCC2.ClassicalContinuation
public import CriticalCollapse.WCC2.MassGapFiniteCone

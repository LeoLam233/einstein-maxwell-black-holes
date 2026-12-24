import C30RSeatEndsTheParameterDependentAngularSeedIsReadByTheActualCappedDoubleAtItsOwnSignedRadiusAndIsLiterallyTheOldTensorAtOne
import C30RSeatEndsTheActualInverseScaledCorotatingChartOfEitherOriginalSignedSwitchIsSmoothWithAnInvertibleFullJacobianAndTheExactPhysicalTimeRowR3
namespace EMClassification.C30RSeatEnds
open Set Function Tod4 Tod3.ChartCovariance ContinuousLinearMap
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
local notation "V" => (ℝ×ℝ×Ω)
variable {M U:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace U][ChartedSpace SpaceModel U]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ U]
variable {H:ClassificationInput (M:=M) (S:=U)}{K:Set (C30RBase H)}{d:K→ℝ}{T I:Type*}[Fintype I]
variable {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T Ω}
variable {L:(ℝ×Ω)≃L[ℝ]SpaceModel}{R:C30RTod5ActualSameTruncationShellRoster A L I}{S:Set ℝ}

/-- This is the cap actually installed on the signed double, with its own
lapse, signed radial scale, and angular drift.  The shift along the backwards
old material label cancels on both pages and all four rescaled columns
refer to the same physical angular chart. -/
theorem the_installed_ordinary_positive_cap_with_its_actual_signed_clock_and_angular_generator_pays_the_full_static_physical_metric_in_the_genuine_unequal_ratio_reader
 (F:C30RTod5OriginalAngularCapSeed R S)(j:T)(s:ℝ)(z:SpaceModel)
 (k:F.kind (R.label j)=.nondegenerate)(sS:s∈S)
 (live:z∈((A.closedWrittenDoubleCover.repackNative L).chart (.inr j)).target)
 (g ε u side κ σ:ℝ)(sig:σ^2=1)(ep:0<ε)(gp:0<g)(branch:side^2=1)
 (gap:F.gapUnits (R.label j)=g)(time:F.timeUnits (R.label j)=1)(gravity:F.κ (R.label j)=κ)
 (radius:c30rTod5PhysicalSignedEndRadius (F.scale (R.label j)) ((L.symm z).1/g)=ε*u)
 (γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)(Y:Ω)(J:Ω→L[ℝ]Ω)
 (angle:∀v w:Ω,F.γ j (s,(L.symm z).2) (J v) (J w)=γ v w)
 (Yt:F.Y j (s,(L.symm z).2)=σ • Y)
 (D:V→E)(columns:∀v:V,c30rTod5TrueSignedTubeColumns L (D v)=
    (σ*v.1,side*g*ε*v.2.1,J (ε • v.2.2)+(-v.1) • Y)):
 ∀v v':V, (ε⁻¹^2)*actualFillingPair4 (F.producesIntrinsicCaps.writtenModel j s z) (D v) (D v')=
   c30rTod5StationaryPhysicalCappedTube (F.Γ j (s,(L.symm z).2)*(κ*u)^2) (F.Γ j (s,(L.symm z).2)) γ 0 v v':=by
 intro v v'
 let E₀:=F.producesIntrinsicCaps
 have h:=(E₀.actualModelRead j s z sS live).2 (D v) (D v')
 rw [columns,columns] at h
 have geom:E₀.timeWeight j (s,z)=F.Γ j (s,(L.symm z).2)*(κ*(ε*u))^2 ∧
       E₀.radialWeight j (s,z)=F.Γ j (s,(L.symm z).2)/g^2 ∧
       E₀.screen j (s,z)=F.γ j (s,(L.symm z).2) ∧ E₀.drift j (s,z)=σ • Y:=by
    let i:=R.label j
    let q:=F.scale i
    let σg:=(L.symm z).1/F.gapUnits i
    let b:=match F.kind i with
        | .asymptoticallyFlat=>c30rTod5TrueOuterRadius q (3*q-|σg|)
        | _=>c30rTod5PhysicalSignedEndRadius q σg
    let y:=(L.symm z).2
    change (F.timeUnits i)^2*(match F.kind i with
        | .asymptoticallyFlat=>c30rTod5TrueADMEndH s/(c30rTod5TrueADMEndQ s)^2
        | .nondegenerate=>F.Γ j (s,y)*(F.κ i*b)^2
        | .degenerate=>F.Γ j (s,y)*b^2)=_ ∧
      (match F.kind i with
        | .asymptoticallyFlat=>c30rTod5TrueADMEndH s
        | .nondegenerate=>F.Γ j (s,y)
        | .degenerate=>F.Γ j (s,y)/b^2)/(F.gapUnits i)^2=_ ∧
      (match F.kind i with | .asymptoticallyFlat=>c30rTod5TrueADMEndH s*b^2 | _=>(1:ℝ)) • F.γ j (s,y)=_ ∧
      F.timeUnits i • (match F.kind i with | .asymptoticallyFlat=>0 | .nondegenerate=>F.Y j (s,y) | .degenerate=>F.Y j (s,y)+b • F.W j (s,y))=_
    dsimp only [b,y,σg,q,i]
    simp only [k,gap,time,gravity,radius,one_pow,one_mul,one_smul,Yt,and_self]
 rw [geom.1,geom.2.1,geom.2.2.1,geom.2.2.2] at h
 rw [h]
 have cancel (x:V):J (ε • x.2.2)+(-x.1) • Y+(σ*x.1) • (σ • Y)=J (ε • x.2.2):=by rw [smul_smul,show σ*x.1*σ=x.1 by linear_combination x.1*sig,neg_smul];abel
 unfold c30rTod5StationaryPhysicalCappedTube
 dsimp only [Prod.fst,Prod.snd]
 rw [cancel,cancel,angle]
 simp only [smul_zero,add_zero,map_smul,_root_.smul_apply,smul_eq_mul]
 field_simp [gp.ne',ep.ne']
 ring_nf <;> simp [branch,sig] <;> ring
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_installed_ordinary_positive_cap_with_its_actual_signed_clock_and_angular_generator_pays_the_full_static_physical_metric_in_the_genuine_unequal_ratio_reader

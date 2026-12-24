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

/-- This is an equality of the full installed tensor of the cap, not
only a causal test on one line.  The rapidly moving physical label in
the inverse clock has time derivative −Y/ε: it cancels the very same Y
in the ADM shift.  No norm of its long time derivative is bounded. -/
theorem the_parameter_dependent_metric_of_the_actual_installed_extreme_cap_pulls_back_exactly_to_its_full_static_cylinder_with_its_same_rotating_drift_on_both_pages
    (F:C30RTod5OriginalAngularCapSeed R S)(j:T)(s:ℝ)(z:SpaceModel)
    (k:F.kind (R.label j)=.degenerate)(sS:s∈S)
    (live:z∈((A.closedWrittenDoubleCover.repackNative L).chart (.inr j)).target)
    (g ε u σ side:ℝ)(ep:0<ε)(up:0<u)(gp:0<g)(sign:σ^2=1)(branch:side^2=1)
    (gap:F.gapUnits (R.label j)=g)(time:F.timeUnits (R.label j)=1)
    (radius:c30rTod5PhysicalSignedEndRadius (F.scale (R.label j)) ((L.symm z).1/g)=ε*u)
    (γ:Ω→L[ℝ]Ω→L[ℝ]ℝ)(Y W w:Ω)(J:Ω→L[ℝ]Ω)
    (angle:∀v v':Ω,F.γ j (s,(L.symm z).2) (J v) (J v')=γ v v')
    (wv:J w=W)
    (Yt:F.Y j (s,(L.symm z).2)=σ • Y)(Wt:F.W j (s,(L.symm z).2)=σ • W)
    (D:V→E)(columns:∀v:V,c30rTod5TrueSignedTubeColumns L (D v)=
      (σ/ε*v.1,side*g*ε*v.2.1,J v.2.2+(-v.1/ε) • Y)):
    ∀v v':V,
      actualFillingPair4 (F.producesIntrinsicCaps.writtenModel j s z) (D v) (D v')=
      c30rTod5StationaryPhysicalCappedTube (F.Γ j (s,(L.symm z).2)*u^2)
        (F.Γ j (s,(L.symm z).2)/u^2) γ (u • w) v v':=by
  intro v v'
  let E₀:=F.producesIntrinsicCaps
  have h:=(E₀.actualModelRead j s z sS live).2 (D v) (D v')
  rw [columns,columns] at h
  have geom:E₀.timeWeight j (s,z)=F.Γ j (s,(L.symm z).2)*(ε*u)^2 ∧
       E₀.radialWeight j (s,z)=F.Γ j (s,(L.symm z).2)/(ε*u)^2/g^2 ∧
       E₀.screen j (s,z)=F.γ j (s,(L.symm z).2) ∧
       E₀.drift j (s,z)=σ • Y+(ε*u) • (σ • W):=by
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
    simp only [k,gap,time,radius,one_pow,one_mul,one_smul,Yt,Wt,and_self]
  rw [geom.1,geom.2.1,geom.2.2.1,geom.2.2.2] at h
  refine h.trans ?_
  have cancel(x:V):J x.2.2+(-x.1/ε) • Y+(σ/ε*x.1) • (σ • Y+(ε*u) • (σ • W))=J (x.2.2+x.1 • (u • w)):=by
    rw [map_add,map_smul,map_smul,wv,smul_add,smul_smul,smul_smul,smul_smul,smul_smul]
    have t:σ/ε*x.1*σ=x.1/ε:=by field_simp;linear_combination x.1*sign
    have r:σ/ε*x.1*(ε*u)*σ=x.1*u:=by field_simp [ep.ne'];ring_nf <;> simp [sign]
    rw [t,r,neg_div,neg_smul]
    abel
  unfold c30rTod5StationaryPhysicalCappedTube
  dsimp only [Prod.fst,Prod.snd]
  rw [cancel,cancel,angle]
  congr 1
  field_simp [ne_of_gt ep,ne_of_gt up,ne_of_gt gp]
  ring_nf <;> simp [sign,branch] <;> ring

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_parameter_dependent_metric_of_the_actual_installed_extreme_cap_pulls_back_exactly_to_its_full_static_cylinder_with_its_same_rotating_drift_on_both_pages

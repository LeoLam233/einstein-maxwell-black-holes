import C30RTod5TheSameTrueHarmonicRindlerAndExtremeEndModelsInstallOneActualCofinalDoubleForTheEntirePositiveDeformationBandR3
import C30RTod5TheExactOriginalInnerCapPairIsTheSameNativeFourMatrixWithItsTrueRadialAndTwoMovingAngularSlotsR3
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology Matrix Tod4 Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false
local notation "Ω" => ℝ×ℝ
local notation "E" => SpaceTimeModel
variable {M S T I:Type*}[TopologicalSpace M][ChartedSpace E M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [Fintype I]{H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
 {K:Set (C30RBase H)}{d:K→ℝ}
 {A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T Ω}
 {L:(ℝ×Ω)≃L[ℝ]SpaceModel}{R:C30RTod5ActualSameTruncationShellRoster A L I}

/-- The positive-gravity cap of the actual filling at *its present* parameter
is the rotating Rindler matrix with that same parameter's two angular fields.
The gap is the signed differential of the physical radial leg, not the
rounded model radius in the metric coefficient. No equality with the
undeformed screen or stationary norm is used. -/
theorem c30rTod6_the_actual_installed_positive_gravity_cap_has_its_genuine_angular_rindler_matrix_in_true_unrounded_radial_units_at_every_parameter_of_the_same_filling_band
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Q:ActualNormalizedErnstPotentials H)
 (band:Set ℝ)(P:C30RTod5OriginalAngularCapSeed R band)(W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Q A L R band)
 (old:Bool×C30RBase H)(terminal j:T)(s:ℝ)(hs:s∈band)
 (same:W.model j=P.producesIntrinsicCaps.writtenModel j)
 (kind:P.kind (R.label j)=.nondegenerate)(unit:P.timeUnits (R.label j)=1)
 (F:E≃L[ℝ]E)(columns:∀v:E,actualAxisRepack (F v)=(v 0,L (P.gapUnits (R.label j)*v 1,(v 2,v 3))))
 (z:E)(x:ActualFillingDouble d)(cap:x∈R.physicalRoom (.cap j)):
 let C:=A.closedWrittenDoubleCover.repackNative L
 let Z:=W.actualWholePhysicalFill old terminal
 let y:=C.chart (.inr j) x
 let θ:Ω:=(z 2,z 3)
 let r:=c30rTod5PhysicalSignedEndRadius (P.scale (R.label j)) (z 1)
 let Γ:=P.Γ j (s,θ)
 let γ:=c30rTod5WrittenSymmetricPlaneGram (fun b:Ω=>P.γ j (s,b)) θ
 let Y:=c30rTod5DegenerateAngleSlots (P.Y j (s,θ))
 y=(actualAxisRepack (F z)).2→
 C30RTod5WrittenTemporalTensor (Z.actualTensor s (.inr j) y) ∧
 ∀u v:E,actualFillingPair4 (Z.actualTensor s (.inr j) y) (F u) (F v)=
   actualFillingPair4 (c30rTod5RindlerStationaryPhysicalMatrix Γ (P.κ (R.label j)*r) γ Y) u v:=by
 classical
 intro C Z y θ r Γ γ Y read
 let D:=P.producesIntrinsicCaps
 let l:=P.gapUnits (R.label j)
 let g:=P.γ j (s,θ)
 let drift:=P.Y j (s,θ)
 have xC:x∈(C.chart (.inr j)).source:=cap.1
 have yy:y∈(C.chart (.inr j)).target:=(C.chart (.inr j)).map_source xC
 have lp:l≠0:=(P.gapUnitsPos _).ne'
 have loc:L.symm y=(l*z 1,θ):=by rw [read,columns z];exact L.symm_apply_apply _
 have locr:(L.symm y).1/l=z 1:=by rw [loc];exact mul_div_cancel_left₀ _ lp
 have locθ:(L.symm y).2=θ:=congrArg Prod.snd loc
 have tar:(s,θ)∈band×ˢ(Prod.snd '' (A.terminal j).target):=by
   have inChart: L.symm y∈(A.writtenDoubleChart (.inr j)).target:=(A.closedWrittenDoubleCover.repackNativeChart_target L (.inr j) y).mp yy
   change actualFillingAbsCollarCoord (L.symm y)∈(A.terminal j).target at inChart
   exact ⟨hs,_,inChart,locθ⟩
 have sym:∀v w,g v w=g w v:=(P.positive j (s,θ) tar).2.1
 have equal:Z.actualTensor s (.inr j) y=D.writtenModel j s y:=by
   have t:Z.actualTensor s (.inr j) y=W.model j s y:=(W.physicalRoomBook old terminal).physicalFilling.actual_physical_filling_reads_its_written_home s hs (.cap j) x cap
   exact t.trans (congrFun (congrFun same s) y)
 obtain ⟨tem,m⟩:=D.actualModelRead j s y hs yy
 refine ⟨equal.symm ▸ tem,?_⟩
 have ctime:D.timeWeight j (s,y)=Γ*(P.κ (R.label j)*r)^2:=by
   change (P.timeUnits (R.label j))^2*(match P.kind (R.label j) with
     | .asymptoticallyFlat=>c30rTod5TrueADMEndH s/(c30rTod5TrueADMEndQ s)^2
     | .nondegenerate=>P.Γ j (s,(L.symm y).2)*(P.κ (R.label j)*(match P.kind (R.label j) with
       | .asymptoticallyFlat=>c30rTod5TrueOuterRadius (P.scale (R.label j)) (3*P.scale (R.label j)-|(L.symm y).1/l|)
       | _=>c30rTod5PhysicalSignedEndRadius (P.scale (R.label j)) ((L.symm y).1/l)))^2
     | .degenerate=>_)=_
   simp only [kind,unit,one_pow,one_mul,locr,locθ,Γ,r]
 have rad:D.radialWeight j (s,y)=Γ/l^2:=by
   change (match P.kind (R.label j) with | .asymptoticallyFlat=>c30rTod5TrueADMEndH s | .nondegenerate=>P.Γ j (s,(L.symm y).2) | .degenerate=>_)/l^2=_
   simp only [kind,locθ,Γ]
 have scr:D.screen j (s,y)=g:=by
   change (match P.kind (R.label j) with | .asymptoticallyFlat=>_ | _=>(1:ℝ)) • P.γ j (s,(L.symm y).2)=_
   simp only [kind,locθ,one_smul,g]
 have dr:D.drift j (s,y)=drift:=by
   change P.timeUnits (R.label j) • (match P.kind (R.label j) with
     | .asymptoticallyFlat=>0 | .nondegenerate=>P.Y j (s,(L.symm y).2) | .degenerate=>_)=_
   simp only [kind,unit,locθ,one_smul,drift]
 have cols(v:E):c30rTod5TrueSignedTubeColumns L (F v)=(v 0,l*v 1,(v 2,v 3)):=by
   dsimp only [c30rTod5TrueSignedTubeColumns];rw [columns v,L.symm_apply_apply]
 intro u v
 rw [equal,m,ctime,rad,scr,dr,cols u,cols v]
 have fom:= (c30rTod5_the_original_fully_read_signed_cap_pairs_are_literally_the_genuine_rindler_and_degenerate_stationary_matrices
    Γ r (P.κ (R.label j)) g sym drift (P.W j (s,θ)) u v).1
 change actualFillingPair4 (c30rTod5RindlerStationaryPhysicalMatrix Γ (P.κ (R.label j)*r) γ Y) u v=_ at fom
 rw [fom]
 have c:(Γ/l^2)*(l*u 1)*(l*v 1)=Γ*u 1*v 1:=by field_simp [lp] <;> ring
 simp only [c30rTod5StationaryPhysicalCappedTube,c30rTod5CapOriginalFourLeg,c]

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_installed_positive_gravity_cap_has_its_genuine_angular_rindler_matrix_in_true_unrounded_radial_units_at_every_parameter_of_the_same_filling_band

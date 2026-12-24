import C30RSeatEndsTheSmoothAngularMotionInAnArbitraryContinuousReceivingChartOfBothRindlerAxesIsAlreadyReadOnOneTruePositiveOrbitBeforeTakingAnyDerivativeAtThePossiblyMissingCornerR2
import C30RSeatEndsARealPositiveNormalPairOfTheActualTerminalClockPaysItsOwnPeriodBoostAndCarriesTheIntrinsicRindlerModelOfItsPhysicalClockZeroCut
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C]

/-- Even an omitted corner only needs the true period identity on its
positive quadrant. No extension of the spacetime Killing flow off that side
is used to constrain the three extended potentials. -/
theorem the_true_original_period_on_the_same_positive_two_normal_wedge_leaves_the_three_literal_ADM_material_potential_germs_invariant_at_every_actual_point_of_their_screen
 (H:ClassificationInput (M:=M) (S:=S)){t₀:ℝ}(adm:RestActualOriginalPhysicalEndReceipt H t₀)
 (Y:Ω×C→M)(κ T a η:ℝ)(ap:0<a)(ep:0<η)
 (boost:∀p∈truePositiveNormalSquare η,(a*p.1,p.2/a)∈truePositiveNormalSquare η→∀y,H.flow.eval T (Y (p,y))=Y ((a*p.1,p.2/a),y))
 (i:C)(A:OriginalCountedPhysicalRindlerPatch H Y κ i)(O:Set E)(op:IsOpen O)(under:O⊆A.O)
 (e b ψ:E→ℝ)(read:∀z∈O,0<z 0→0<z 1→e z=adm.electric (A.X z) ∧ b z=adm.magnetic (A.X z) ∧ ψ z=adm.twist (A.X z)):
 ∀y∈O,y 0=0→y 1=0→∀ᶠ z in 𝓝 y,0<z 0→0<z 1→
   let w:=gncActualFourQuadrantBoostCL a z
   e z=e w ∧ b z=b w ∧ ψ z=ψ w:=by
 intro y hy h0 h1
 let B:=gncActualFourQuadrantBoostCL a
 have by₀:B y=y:=(gnc_actual_four_quadrant_boost_is_same_linear_map a y).trans
                   (gnc_actual_four_quadrant_boost_fixes_whole_label_axis a y h0 h1)
 have bb:Tendsto B (𝓝 y) (𝓝 y):=by simpa only [by₀] using (B.continuous.continuousAt : ContinuousAt B y).tendsto
 let V:Set E:=O ∩ ({z:E|z 0<η} ∩ {z:E|z 1<η})
 have vo:IsOpen V:=op.inter ((isOpen_lt (axisRead 0).continuous continuous_const).inter (isOpen_lt (axisRead 1).continuous continuous_const))
 have hv:y∈V:=⟨hy,by change y 0<η; rw [h0];exact ep,by change y 1<η;rw [h1];exact ep⟩
 filter_upwards [vo.mem_nhds hv,bb (vo.mem_nhds hv)] with z zu bz
 intro p q w
 have co:(w 0=a*z 0)∧(w 1=z 1/a)∧(w 2=z 2)∧(w 3=z 3):=by
   change (B z 0=a*z 0)∧(B z 1=z 1/a)∧(B z 2=z 2)∧(B z 3=z 3)
   rw [show B z=gncActualFourQuadrantBoost a z from gnc_actual_four_quadrant_boost_is_same_linear_map a z]
   exact gnc_actual_four_quadrant_boost_reads_all_coordinates a z
 have wp:0<w 0:=co.1.symm ▸ mul_pos ap p
 have wq:0<w 1:=co.2.1.symm ▸ div_pos q ap
 have cz:=A.positive_room z (under zu.1) p q
 have cw:=A.positive_room w (under bz.1) wp wq
 have sz:(z 0,z 1)∈truePositiveNormalSquare η:=⟨⟨p,zu.2.1⟩,q,zu.2.2⟩
 have sw:(w 0,w 1)∈truePositiveNormalSquare η:=⟨⟨wp,bz.2.1⟩,wq,bz.2.2⟩
 have move:H.flow.eval T (A.X z)=A.X w:=by
   rw [cz.2.2.1,cw.2.2.1,co.1,co.2.1,co.2.2.1,co.2.2.2]
   apply boost (z 0,z 1) sz
   simpa only [co.1,co.2.1] using sw
 obtain ⟨ee,mm⟩:=adm.potentialsStationary (A.X z) cz.2.1 T
 have tt:=adm.twistStationary (A.X z) cz.2.1 T
 obtain ⟨ez,bz',tz⟩:=read z zu.1 p q
 obtain ⟨ew,bw,tw⟩:=read w bz.1 wp wq
 exact ⟨ez.trans (ee.symm.trans ((congrArg adm.electric move).trans ew.symm)),
        bz'.trans (mm.symm.trans ((congrArg adm.magnetic move).trans bw.symm)),
        tz.trans (tt.symm.trans ((congrArg adm.twist move).trans tw.symm))⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_original_period_on_the_same_positive_two_normal_wedge_leaves_the_three_literal_ADM_material_potential_germs_invariant_at_every_actual_point_of_their_screen

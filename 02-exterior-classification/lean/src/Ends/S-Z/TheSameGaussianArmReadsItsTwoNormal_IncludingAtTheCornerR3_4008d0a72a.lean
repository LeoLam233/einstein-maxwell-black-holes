import C30RSeatEndsTwoOriginalSignedChartRoomsOfTheSameCompletedPhysicalArmIdentifyTheirGenuineSimultaneousNormalExponentialFlightsByOnlyTheOriginalAngularRelabellingR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4 WedgeEdge ClassificationInput
noncomputable section
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]

/-- Normal entries are ordered here in the native signed arm. Passing
from oriented future/past parameters is done before this coordinate map. -/
def nativeArmNormalCoord(i:C)(z:Ω×C):E:=
    z.1.1 • eAxis 0+z.1.2 • eAxis 1+((chartAt Ω i) z.2).1 • eAxis 2+
      ((chartAt Ω i) z.2).2 • eAxis 3

theorem nativeArmNormalCoord_values (i:C)(z:Ω×C):
    let w:=nativeArmNormalCoord i z
    w 0=z.1.1 ∧ w 1=z.1.2 ∧ (w 2,w 3)=chartAt Ω i z.2:=by
  intro w;simp [w,nativeArmNormalCoord,eAxis]

theorem nativeArmNormalCoord_continuousAt (i:C)(z:Ω×C)(hz:z.2∈(chartAt Ω i).source):
    ContinuousAt (nativeArmNormalCoord i) z:=by
  have s:ContinuousAt (fun w:Ω×C=>(chartAt Ω i) w.2) z:=((chartAt Ω i).continuousAt hz).comp continuousAt_snd
  exact (((continuousAt_fst.fst.smul continuousAt_const).add (continuousAt_fst.snd.smul continuousAt_const)).add
     (s.fst.smul continuousAt_const)).add (s.snd.smul continuousAt_const)

theorem nativeArmNormalCoord_stationary_relabelling_at_zero_time (κ:ℝ)(i j:C)(z:Ω×C)(hi:z.2∈(chartAt Ω i).source):
    originalGaussianMovingArmChange κ 0 (fun (_:ℝ)(y:C)=>y) i j (nativeArmNormalCoord i z)=nativeArmNormalCoord j z:=by
  obtain ⟨p,q,k⟩:=nativeArmNormalCoord_values i z
  obtain ⟨p',q',k'⟩:=nativeArmNormalCoord_values j z
  obtain ⟨a,b,c⟩:=actual_material_arm_change_has_its_literal_four_columns_of_position κ 0 (fun (_:ℝ)(y:C)=>y) i j (nativeArmNormalCoord i z)
  rw [k,(chartAt Ω i).left_inv hi] at c
  ext l;fin_cases l
  · change (originalGaussianMovingArmChange κ 0 (fun (_:ℝ)(y:C)=>y) i j (nativeArmNormalCoord i z)) 0=(nativeArmNormalCoord j z) 0
    simpa only [mul_zero,Real.exp_zero,one_mul,p,p'] using a
  · change (originalGaussianMovingArmChange κ 0 (fun (_:ℝ)(y:C)=>y) i j (nativeArmNormalCoord i z)) 1=(nativeArmNormalCoord j z) 1
    simpa only [mul_zero,Real.exp_zero,div_one,q,q'] using b
  · exact congrArg Prod.fst (c.trans k'.symm)
  · exact congrArg Prod.snd (c.trans k'.symm)

def nativeArmAngularFootroom (i:C)(V:Set E):Set C:=
    (chartAt Ω i).source∩(fun k:C=>nativeArmNormalCoord i (0,k)) ⁻¹' V

theorem nativeArmAngularFootroom_isOpen (i:C)(V:Set E)(vo:IsOpen V):IsOpen (nativeArmAngularFootroom i V):=by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have h:ContinuousAt (fun k:C=>((0:Ω),k)) y:=continuousAt_const.prodMk continuousAt_id
  have read:ContinuousAt (fun k:C=>nativeArmNormalCoord i (0,k)) y:=(nativeArmNormalCoord_continuousAt i _ hy.1).comp h
  exact inter_mem ((chartAt Ω i).open_source.mem_nhds hy.1) (read (vo.mem_nhds hy.2))

theorem nativeArmAngularFootroom_contains_the_original_center (i:C)(V:Set E)
    (h:((chartAt Ω i) i).1 • eAxis 2+((chartAt Ω i) i).2 • eAxis 3∈V):i∈nativeArmAngularFootroom i V:=by
  refine ⟨mem_chart_source Ω i,?_⟩
  change nativeArmNormalCoord i ((0:Ω),i)∈V
  simpa only [nativeArmNormalCoord,Prod.fst_zero,Prod.snd_zero,zero_smul,zero_add] using h

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.nativeArmNormalCoord_stationary_relabelling_at_zero_time
#print axioms EMClassification.C30RSeatEnds.nativeArmAngularFootroom_isOpen

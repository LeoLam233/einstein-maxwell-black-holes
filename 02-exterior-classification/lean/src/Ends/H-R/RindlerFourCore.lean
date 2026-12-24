import C30RSeatEndsRindlerTrace
import C30RSeatEndsCornerGamma
import C30RSeatEndsCornerClockExact
open Set Filter Function Topology Matrix
open scoped Topology Manifold ContDiff Matrix
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.ClassificationInput Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
set_option backward.isDefEq.respectTransparency false

abbrev MaterialFourSpace := Fin 4→ℝ

def materialFourCartesian {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (V:(ℝ×ℝ)≃L[ℝ]Y) : MaterialFourSpace→L[ℝ](ℝ×ℝ×Y) :=
  let a:=fun i:Fin 4=>ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 4=>ℝ) i
  (a 0).prod ((a 1).prod (V.toContinuousLinearMap.comp ((a 2).prod (a 3))))

theorem materialFourCartesian_bijective {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (V:(ℝ×ℝ)≃L[ℝ]Y):Bijective (materialFourCartesian V):=by
  constructor
  · intro a b eq
    change (a 0,a 1,V (a 2,a 3))=(b 0,b 1,V (b 2,b 3)) at eq
    have top:=congrArg (fun u:ℝ×ℝ×Y=>u.1) eq
    have mid:=congrArg (fun u:ℝ×ℝ×Y=>u.2.1) eq
    have tail: (a 2,a 3)=(b 2,b 3):=V.injective (congrArg (fun u:ℝ×ℝ×Y=>u.2.2) eq)
    funext i;fin_cases i
    · exact top
    · exact mid
    · exact congrArg Prod.fst tail
    · exact congrArg Prod.snd tail
  · rintro ⟨u,v,y⟩
    let x:MaterialFourSpace:=![u,v,(V.symm y).1,(V.symm y).2]
    refine ⟨x,?_⟩
    change (u,v,V ((V.symm y).1,(V.symm y).2))=(u,v,y)
    simp

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.materialFourCartesian_bijective

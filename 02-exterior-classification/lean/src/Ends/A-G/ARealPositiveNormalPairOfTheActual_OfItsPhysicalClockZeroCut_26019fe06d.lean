import C30RSeatEndsTheVerySameWhollyAttainedCountedClockWriterAndItsExactPositiveNormalPairReadingsPayThePhysicalBoostAndAllMetricAndFaradayOrdersOnThatSingleSignedTubeR3
import C30RSeatEndsTheUnchangedPhysicalFiniteRindlerChartsHaveTheirTotallyGeodesicZeroSectionsAndANonzeroUniformTimelikeTimeLegInEveryExteriorStationaryTranslateOfTheirActualDeepTubeR2
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology ClassificationInput Tod4 WedgeEdge
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
variable {M S:Type*} [TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S] [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The model is tied to the actual affine time and the named zero section of
the ultimately glued stationary product.  In the wholly attained case, the
angular body is the actual range of the marks; on a partly missing component
it is the original component itself.  There is no assertion that a missing
center has a physical representative. -/
def OriginalNormalizedMixedTerminalRindlerFieldsForThisVeryClockAndItsActualClockZeroCut
 {C K:Type*}[TopologicalSpace C][TopologicalSpace K](H:ClassificationInput (M:=M) (S:=S))
 (P:StationaryFlow C)(mark:C→K)(t:M→ℝ)(zero:ℝ→C→M):Prop :=
 Continuous mark ∧ Injective mark ∧ Surjective mark ∧
 ∃ (κ T a η:ℝ)(Y:(ℝ×ℝ)×K→M)(X:ℝ→ℝ→C→M)(ρ:M→ℝ),
 0<κ ∧ 0<T ∧ 1<a ∧ a=Real.exp (κ*T) ∧ 0<η ∧ (∀y,P.eval T y=y) ∧
 OriginalFiniteTrueAllTimeRindlerAtlas H Y κ ∧
 OriginalActualRindlerZeroSectionsAndUniformTimeLegOnTheSameTube H Y κ ∧
 (∀s y,zero s y=Y ((Real.exp (-s),Real.exp (-s)),mark y)) ∧
 (∀u v:ℝ,(u,v)∈truePositiveNormalSquare η→∀y,X u v y=Y ((u,v),mark y)) ∧
 (∀u v:ℝ,0<u→0<v→Real.sqrt (u*v)<η→∀y,
   X u v y∈H.outside ∧ ρ (X u v y)=Real.sqrt (u*v) ∧ t (X u v y)=(Real.log u-Real.log v)/(2*κ)) ∧
 ∀p∈truePositiveNormalSquare η,(a*p.1,p.2/a)∈truePositiveNormalSquare η→∀m,
   H.flow.eval T (Y (p,m))=Y ((a*p.1,p.2/a),m)

theorem the_actual_positive_pairs_of_a_balanced_stationary_terminal_clock_recover_the_period_boost_of_its_same_zero_time_diagonal
 {C:Type*}[TopologicalSpace C](H:ClassificationInput (M:=M) (S:=S))(P:StationaryFlow C)
 (κ T a d η:ℝ)(G:(ℝ×ℝ)×C→M)(X:ℝ→ℝ→C→M)
 (kp:0<κ)(tp:0<T)(gt:1<a)(rate:κ=Real.log a/T)(ep:0<η)(ed:η<d)
 (period:∀y,P.eval T y=y)
 (pos:∀u v:ℝ,(u,v)∈truePositiveNormalSquare d→∀y,X u v y=G ((u,v),y))
 (inside:∀u v:ℝ,0<u→0<v→Real.sqrt (u*v)<η→∀y,X u v y∈H.outside)
 (flow:∀r>0,∀s y,X (r*Real.exp (κ*s)) (r*Real.exp (-(κ*s))) y=H.flow.eval s (G ((r,r),P.eval (-s) y))) :
 a=Real.exp (κ*T) ∧
 (∀p∈truePositiveNormalSquare η,∀y,G (p,y)∈H.outside) ∧
 (∀p∈truePositiveNormalSquare η,(a*p.1,p.2/a)∈truePositiveNormalSquare η→∀y,
    H.flow.eval T (G (p,y))=G ((a*p.1,p.2/a),y)):=by
 classical
 have ap:0<a:=zero_lt_one.trans gt
 have ea:Real.exp (κ*T)=a:=by rw [rate,div_mul_cancel₀ _ tp.ne',Real.exp_log ap]
 have incl(p:ℝ×ℝ)(h:p∈truePositiveNormalSquare η):p∈truePositiveNormalSquare d:=
   ⟨⟨h.1.1,h.1.2.trans ed⟩,⟨h.2.1,h.2.2.trans ed⟩⟩
 refine ⟨ea.symm,?_,?_⟩
 · intro p h y
   have small:Real.sqrt (p.1*p.2)<η:=(Real.sqrt_lt' ep).2 (by
     rw [pow_two];exact mul_lt_mul'' h.1.2 h.2.2 h.1.1.le h.2.1.le)
   exact (pos p.1 p.2 (incl p h) y) ▸ inside _ _ h.1.1 h.2.1 small y
 · intro p h ha y
   let r:=Real.sqrt (p.1*p.2)
   let s:=Real.log (p.1/r)/κ
   have rp:0<r:=Real.sqrt_pos.2 (mul_pos h.1.1 h.2.1)
   have sq:r^2=p.1*p.2:=Real.sq_sqrt (mul_pos h.1.1 h.2.1).le
   have ks:κ*s=Real.log (p.1/r):=by dsimp only [s];field_simp [kp.ne']
   have es:Real.exp (κ*s)=p.1/r:=by rw [ks,Real.exp_log (div_pos h.1.1 rp)]
   have e₁:r*Real.exp (κ*s)=p.1:=by rw [es];field_simp [rp.ne']
   have e₂:r*Real.exp (-(κ*s))=p.2:=by
     rw [Real.exp_neg,es,inv_div]
     field_simp [h.1.1.ne']
     nlinarith only [sq]
   have e₃:r*Real.exp (κ*(T+s))=a*p.1:=by rw [mul_add,Real.exp_add,ea,←e₁];ring
   have e₄:r*Real.exp (-(κ*(T+s)))=p.2/a:=by
     rw [mul_add,neg_add,Real.exp_add,Real.exp_neg (κ*T),ea,←e₂,div_eq_mul_inv];ring
   have back:P.eval (-T) y=y:=by
     calc
       _=P.eval (-T) (P.eval T y):=congrArg _ (period y).symm
       _=y:=by rw [←P.add,neg_add_cancel,P.zero]
   have marker:P.eval (-(T+s)) y=P.eval (-s) y:=by rw [show -(T+s)=(-s)+(-T) by ring,P.add,back]
   have xs:=flow r rp s y;rw [e₁,e₂] at xs
   have xt:=flow r rp (T+s) y;rw [e₃,e₄,marker] at xt
   calc
     H.flow.eval T (G (p,y))=H.flow.eval T (X p.1 p.2 y):=congrArg _ (pos _ _ (incl _ h) y).symm
     _=H.flow.eval (T+s) (G ((r,r),P.eval (-s) y)):=by rw [xs,H.flow.add]
     _=X (a*p.1) (p.2/a) y:=xt.symm
     _=G ((a*p.1,p.2/a),y):=pos _ _ (incl _ ha) y
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_positive_pairs_of_a_balanced_stationary_terminal_clock_recover_the_period_boost_of_its_same_zero_time_diagonal

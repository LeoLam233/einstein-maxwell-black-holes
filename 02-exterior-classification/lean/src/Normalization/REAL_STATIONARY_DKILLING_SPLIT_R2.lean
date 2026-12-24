import TOD4_SPATIAL_EXTERIOR_PULLBACK_R2
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! In an actual stationary product, (gT) = -f dt+b.
The following exterior derivative retains the df term and
the original (unclipped) spatial db in exactly the same chart. -/
namespace EMClassification
open Set Filter Function Tod4
open scoped Topology
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 4300

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def normStationaryKillingSection (f : E→ℝ) (b : SectionCovector E) :
    SectionCovector (ℝ×E) :=
  fun z=> -(f z.2) • ContinuousLinearMap.fst ℝ ℝ E+
    (b z.2).comp (ContinuousLinearMap.snd ℝ ℝ E)

theorem norm_stationary_KillingSection_evaluation
    (f : E→ℝ) (b : SectionCovector E) (z U : ℝ×E) :
    normStationaryKillingSection f b z U= -(f z.2)*U.1+b z.2 U.2 := rfl

theorem norm_actual_stationary_dKilling_dt_df_db
    (f : E→ℝ) (b : SectionCovector E) (z U W : ℝ×E)
    (fr : DifferentiableAt ℝ f z.2) (br : DifferentiableAt ℝ b z.2) :
    let A := normStationaryKillingSection f b
    DifferentiableAt ℝ A z ∧
      sectionExteriorAt A z U W=
      U.1*(fderiv ℝ f z.2 W.2)-W.1*(fderiv ℝ f z.2 U.2)+sectionExteriorAt b z.2 U.2 W.2 := by
  intro A
  let d : (ℝ×E)→L[ℝ]E := ContinuousLinearMap.snd ℝ ℝ E
  have dF := fr.hasFDerivAt.comp z d.hasFDerivAt
  have dB := br.hasFDerivAt.comp z d.hasFDerivAt
  have ar : DifferentiableAt ℝ A z := by
    apply DifferentiableAt.add
    · exact dF.differentiableAt.neg.smul (differentiableAt_const _)
    · exact dB.differentiableAt.clm_comp (differentiableAt_const _)
  have direction (P Q : ℝ×E) :
      fderiv ℝ A z P Q= - (fderiv ℝ f z.2 P.2)*Q.1+ fderiv ℝ b z.2 P.2 Q.2 := by
    have mp := (dF.neg.mul_const Q.1).add (dB.clm_apply (hasFDerivAt_const Q.2 z))
    have mq := ar.hasFDerivAt.clm_apply (hasFDerivAt_const Q z)
    have qi : (fun y=>A y Q)=(fun y:ℝ×E=> -(f y.2)*Q.1+b y.2 Q.2) :=
      funext (fun y=>norm_stationary_KillingSection_evaluation f b y Q)
    rw [qi] at mq
    simpa [d,mul_comm] using congrArg (fun L:(ℝ×E)→L[ℝ]ℝ=>L P) (mq.unique mp)
  refine ⟨ar,?_⟩
  change fderiv ℝ A z U W-fderiv ℝ A z W U=
    U.1*(fderiv ℝ f z.2 W.2)-W.1*(fderiv ℝ f z.2 U.2)+
      (fderiv ℝ b z.2 U.2 W.2-fderiv ℝ b z.2 W.2 U.2)
  rw [direction U W,direction W U]
  ring

theorem norm_actual_dKilling_dt_df_db_from_same_germ
    (A : SectionCovector (ℝ×E)) (f : E→ℝ) (b : SectionCovector E) (z U W : ℝ×E)
    (fr : DifferentiableAt ℝ f z.2) (br : DifferentiableAt ℝ b z.2)
    (germ : A=ᶠ[𝓝 z] normStationaryKillingSection f b) :
    sectionExteriorAt A z U W=
      U.1*(fderiv ℝ f z.2 W.2)-W.1*(fderiv ℝ f z.2 U.2)+sectionExteriorAt b z.2 U.2 W.2 := by
  have r := (norm_actual_stationary_dKilling_dt_df_db f b z U W fr br).2
  unfold sectionExteriorAt at r ⊢
  rw [germ.fderiv_eq]
  exact r

end
end EMClassification
#print axioms EMClassification.norm_actual_stationary_dKilling_dt_df_db
#print axioms EMClassification.norm_actual_dKilling_dt_df_db_from_same_germ

import C30RTod5OneFiniteCoverOfTheActualMixedAngularComponentPaysTheSameRelativeClockOnItsEntireTrueStationaryTailR3
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace EMClassification.Tod4
open Set Function Filter Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "E" => C30RTod5BalancedNormalCoord
local notation "I₄" => 𝓘(ℝ,E)

def c30rTod5NormalReaderA : E→L[ℝ]ℝ:=ContinuousLinearMap.fst ℝ ℝ (ℝ×(ℝ×ℝ))
def c30rTod5NormalReaderB : E→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)).comp
  (ContinuousLinearMap.snd ℝ ℝ (ℝ×(ℝ×ℝ)))

/-- Differentiating the actual coordinate readings, with no substitution
for the physical scalar away from the positive quadrant. -/
theorem c30rTod5_the_actual_two_normal_logarithms_have_the_same_exact_rescaled_jets
    {M:Type*} (F:E→M) (t ρ:M→ℝ) (r κ:ℝ) (rp:0<r)
    (twrite:(t∘F)=ᶠ[𝓝 (0:E)](fun z=>(Real.log (r+z.1)-Real.log (r+z.2.1))/(2*κ)))
    (dwrite:ρ∘F=ᶠ[𝓝 (0:E)](fun z=>Real.sqrt ((r+z.1)*(r+z.2.1)))) :
    fderiv ℝ (t∘F) 0 = r⁻¹ • ((2*κ)⁻¹ • (c30rTod5NormalReaderA-c30rTod5NormalReaderB)) ∧
    fderiv ℝ ((fun q=> -Real.log (ρ q))∘F) 0 =
       r⁻¹ • ((-(2:ℝ)⁻¹) • (c30rTod5NormalReaderA+c30rTod5NormalReaderB)) := by
  let da:=c30rTod5NormalReaderA
  let db:=c30rTod5NormalReaderB
  have A:HasFDerivAt (fun z:E=>r+z.1) da 0:=da.hasFDerivAt.const_add r
  have B:HasFDerivAt (fun z:E=>r+z.2.1) db 0:=db.hasFDerivAt.const_add r
  have a:HasFDerivAt (fun z:E=>Real.log (r+z.1)) (r⁻¹ • da) 0:=by
    simpa only [Prod.fst_zero,add_zero] using (A.log (by simpa using rp.ne'))
  have b:HasFDerivAt (fun z:E=>Real.log (r+z.2.1)) (r⁻¹ • db) 0:=by
    simpa only [Prod.snd_zero,Prod.fst_zero,add_zero] using (B.log (by simpa using rp.ne'))
  constructor
  · rw [twrite.fderiv_eq]
    have eq:(fun z:E=>(Real.log (r+z.1)-Real.log (r+z.2.1))/(2*κ))=
      (fun z:E=>(2*κ)⁻¹ • (Real.log (r+z.1)-Real.log (r+z.2.1))):=funext (fun _=>div_eq_inv_mul _ _)
    let cT:ℝ:=(2*κ)⁻¹
    have bb:HasFDerivAt (fun z:E=>cT • (Real.log (r+z.1)-Real.log (r+z.2.1)))
      (cT • (r⁻¹ • da-r⁻¹ • db)) 0:=(a.sub b).const_smul cT
    rw [eq]
    refine bb.fderiv.trans ?_
    change cT • (r⁻¹ • da-r⁻¹ • db)=r⁻¹ • (cT • (da-db))
    apply ContinuousLinearMap.ext
    intro v
    simp only [smul_apply,sub_apply,smul_eq_mul]
    ring
  · have Apos:∀ᶠ z:E in 𝓝 0,0<r+z.1:= A.continuousAt.eventually (Ioi_mem_nhds (by simpa using rp))
    have Bpos:∀ᶠ z:E in 𝓝 0,0<r+z.2.1:= B.continuousAt.eventually (Ioi_mem_nhds (by simpa using rp))
    have write:((fun q:M=> -Real.log (ρ q))∘F)=ᶠ[𝓝 (0:E)]
      (fun z:E=> (-(2:ℝ)⁻¹) • (Real.log (r+z.1)+Real.log (r+z.2.1))) := by
      filter_upwards [dwrite,Apos,Bpos] with z eq ap bp
      change -Real.log (ρ (F z))=_
      change ρ (F z)=_ at eq
      rw [eq, Real.log_sqrt (mul_pos ap bp).le,Real.log_mul ap.ne' bp.ne',smul_eq_mul]
      ring
    let cL:ℝ:= -(2:ℝ)⁻¹
    have bb:HasFDerivAt (fun z:E=>cL • (Real.log (r+z.1)+Real.log (r+z.2.1)))
      (cL • (r⁻¹ • da+r⁻¹ • db)) 0:=(a.add b).const_smul cL
    change fderiv ℝ ((fun q=> -Real.log (ρ q))∘F) 0 = r⁻¹ • (cL • (da+db))
    calc
      _ = cL • (r⁻¹ • da+r⁻¹ • db):=write.fderiv_eq.trans bb.fderiv
      _ = _ := by rw [←smul_add,smul_comm]

variable {M:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]

/-- At an actual positive event, changing the log ratio at fixed physical
radius and fixed material angle differentiates to the image of the normal
difference. Its scalar is positive for the original boost direction. -/
theorem c30rTod5_the_actual_positive_balanced_log_velocity_is_its_four_dimensional_normal_difference
    (F:E→M) (r κ:ℝ) (y:ℝ×ℝ) (Fs:MDifferentiableAt I₄ STModel F (r,(r,y)))
    (J:ℝ→M) (read:J=ᶠ[𝓝 (0:ℝ)](fun s=>F (r*Real.exp (κ*s),(r*Real.exp (-(κ*s)),y)))) :
    (show SpaceTimeModel from velocity J 0) =
      (κ*r) • (show SpaceTimeModel from mfderiv I₄ STModel F (r,(r,y)) (1,(-1,0))) := by
  let Q:ℝ→E:=fun s=>(r*Real.exp (κ*s),(r*Real.exp (-(κ*s)),y))
  have Q0:Q 0=(r,(r,y)):=by simp [Q]
  have ea:HasDerivAt (fun s:ℝ=>r*Real.exp (κ*s)) (r*κ) 0 := by
    have u:HasDerivAt (fun s:ℝ=>κ*s) κ 0:=by simpa using (hasDerivAt_id (0:ℝ)).const_mul κ
    simpa only [mul_zero,Real.exp_zero,one_mul] using (u.exp.const_mul r)
  have eb:HasDerivAt (fun s:ℝ=>r*Real.exp (-(κ*s))) (r*(-κ)) 0 := by
    have u:HasDerivAt (fun s:ℝ=>(-κ)*s) (-κ) 0:=by simpa using (hasDerivAt_id (0:ℝ)).const_mul (-κ)
    simpa only [neg_mul,mul_zero,neg_zero,Real.exp_zero,one_mul] using (u.exp.const_mul r)
  let A:ℝ→L[ℝ]ℝ:=ContinuousLinearMap.toSpanSingleton ℝ (r*κ)
  let B:ℝ→L[ℝ]ℝ:=ContinuousLinearMap.toSpanSingleton ℝ (r*(-κ))
  have hC:HasFDerivAt (fun _ :ℝ=>y) (0:ℝ→L[ℝ](ℝ×ℝ)) 0:=hasFDerivAt_const (c:=y) 0
  have hB:HasFDerivAt (fun s:ℝ=>(r*Real.exp (-(κ*s)),y)) (B.prod 0) 0:=eb.hasFDerivAt.prodMk hC
  have dq:HasFDerivAt Q (A.prod (B.prod 0)) 0:=ea.hasFDerivAt.prodMk hB
  have qm:MDifferentiableAt RModel I₄ Q 0:=dq.differentiableAt.mdifferentiableAt
  have hFs:MDifferentiableAt I₄ STModel F (Q 0):=Q0.symm ▸ Fs
  have chain:=mfderiv_comp_apply (I:=RModel) (I':=I₄) (I'':=STModel) 0 hFs qm 1
  have dv:(show E from mfderiv RModel I₄ Q 0 (1:ℝ))=(κ*r) • (1,(-1,0)):=by
    have d:(show ℝ→L[ℝ]E from mfderiv RModel I₄ Q 0)=fderiv ℝ Q 0:=mfderiv_eq_fderiv
    have h:=congrArg (fun A:ℝ→L[ℝ]E=>A 1) (d.trans dq.fderiv)
    change (show E from mfderiv RModel I₄ Q 0 (1:ℝ))=(1*(r*κ),(1*(r*(-κ)),0)) at h
    rw [h]
    ext <;> simp [mul_comm]
  have eqq:(show SpaceTimeModel from velocity J 0)=(show SpaceTimeModel from mfderiv RModel STModel (F∘Q) 0 1) :=
    congrArg (fun L:ℝ→L[ℝ]SpaceTimeModel=>L 1) (read.mfderiv_eq (I:=RModel) (I':=STModel))
  let Q₁:ℝ→L[ℝ]E:=mfderiv RModel I₄ Q 0
  let F₁:E→E→L[ℝ]SpaceTimeModel:=fun z=>mfderiv I₄ STModel F z
  have call:(show SpaceTimeModel from mfderiv RModel STModel (F∘Q) 0 1)=F₁ (Q 0) (Q₁ 1):=chain
  have vQ:Q₁ 1=(κ*r) • (1,(-1,0)):=dv
  calc
    _ = F₁ (Q 0) (Q₁ 1) := eqq.trans call
    _ = F₁ (Q 0) ((κ*r) • (1,(-1,0))) := congrArg (F₁ (Q 0)) vQ
    _ = (κ*r) • F₁ (Q 0) (1,(-1,0)) := (F₁ (Q 0)).map_smul _ _
    _ = _ := congrArg (fun z:E=>(κ*r) • F₁ z (1,(-1,0))) Q0

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_two_normal_logarithms_have_the_same_exact_rescaled_jets
#print axioms EMClassification.Tod4.c30rTod5_the_actual_positive_balanced_log_velocity_is_its_four_dimensional_normal_difference

import C30RSeatEndsMaterialTangentInAtlas
import C30RSeatEndsTrueTransverseTimeNormal
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
/-- In a genuine native angular chart the time column, outward normal
and both metric screen slots belong to the same physical sheet. The
radial row is precisely dt: the angular columns may have arbitrary
coordinates and are not assumed orthonormal. -/
theorem writing_the_same_material_immersion_in_any_of_its_true_angle_charts_pays_its_rank_screen_and_the_same_transverse_null_on_the_whole_open_room
    {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
    (H:ClassificationInput (M:=M) (S:=S))(V:ℝ×C→M)(y:C)
    (γ:C→(ℝ×ℝ)→L[ℝ](ℝ×ℝ)→L[ℝ]ℝ)(N:(w:ℝ×C)→TVec (V w)):
    let E:=ℝ×(ℝ×ℝ);let I:=𝓘(ℝ,ℝ×ℝ);let A:=RModel.prod I;let L:=𝓘(ℝ,E)
    let e:=chartAt (ℝ×ℝ) y;let Z:=fun z:E=>(z.1,e.symm z.2);let b:=V∘Z
    let D:=fun w=>mfderiv A STModel V w;let J:=fun z=>mfderiv L STModel b z
    ContMDiff A STModel ∞ V→(∀w,Injective (D w))→
    (∀w,∀a b:E,H.g (V w) (D w a) (D w b)=γ w.2 a.2 b.2)→
    (∀x a,a≠0→0<γ x a a)→(∀w,H.g (V w) (D w (1,0)) (H.timeDirection (V w))<0)→
    (∀w,H.g (V w) (D w (1,0)) (N w)=1 ∧ (∀a:ℝ×ℝ,H.g (V w) (D w (0,a)) (N w)=0) ∧
      H.g (V w) (N w) (N w)=0)→
    ∀z:E,z.2∈e.target→
      ContMDiffAt L STModel ∞ b z ∧ Injective (J z) ∧
      (∀v:E,H.g (b z) (J z (1,0)) (J z v)=0) ∧
      H.g (b z) (J z (1,0)) (H.timeDirection (b z))<0 ∧
      0<horizonScreenGramDet (H.g (b z)) (J z (0,(1,0))) (J z (0,(0,1))) ∧
      (H.originalHorizonPhysicalTransverse (b z) (J z (1,0)) (J z (0,(1,0))) (J z (0,(0,1))) (H.timeDirection (b z))=N (Z z)) ∧
      ∀v:E,H.g (b z) (J z v) (N (Z z))=v.1:=by
  intro E I A L e Z b D J smooth rank metric pos direction normal z hz
  let w:=Z z
  have vs:ContMDiffAt I I ∞ e.symm z.2:=(contMDiffOn_chart_symm (I:=I) (x:=y)).contMDiffAt (e.open_target.mem_nhds hz)
  have fs:ContMDiffAt I I ∞ e (e.symm z.2):=(contMDiffOn_chart (I:=I) (x:=y)).contMDiffAt (e.open_source.mem_nhds (e.map_target hz))
  let B:=mfderiv I I e.symm z.2
  have inj:Injective B:=by
    have eq:e∘e.symm=ᶠ[𝓝 z.2]id:=by filter_upwards [e.open_target.mem_nhds hz] with t ht;exact e.right_inv ht
    have der:=eq.mfderiv_eq (I:=I) (I':=I)
    rw [mfderiv_comp z.2 (fs.mdifferentiableAt (by decide)) (vs.mdifferentiableAt (by decide)),mfderiv_id] at der
    have u(v:ℝ×ℝ):mfderiv I I e (e.symm z.2) (B v)=v:=DFunLike.congr_fun der v
    exact fun v t h=>(u v).symm.trans ((congrArg (mfderiv I I e (e.symm z.2)) h).trans (u t))
  have f:ContMDiffAt L RModel ∞ (Prod.fst:E→ℝ) z:=contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  have s:ContMDiffAt L I ∞ (Prod.snd:E→ℝ×ℝ) z:=contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  have dz:ContMDiffAt L A ∞ Z z:=f.prodMk (vs.comp z s)
  have zv(a:E):mfderiv L A Z z a=(a.1,B a.2):=by
    change mfderiv L A (fun w:E=>(Prod.fst w,e.symm (Prod.snd w))) z a=_
    let A₁:E→ℝ:=Prod.fst
    let A₂:E→C:=e.symm ∘ Prod.snd
    have eq:=mfderiv_prodMk (f:=A₁) (g:=A₂) (f.mdifferentiableAt (by decide)) ((vs.comp z s).mdifferentiableAt (by decide))
    have val:=DFunLike.congr_fun eq a
    refine val.trans ?_
    have fst:mfderiv L RModel (Prod.fst:E→ℝ) z a=a.1:=by rw [mfderiv_eq_fderiv,fderiv_fst];rfl
    have snd:mfderiv L I (Prod.snd:E→ℝ×ℝ) z a=a.2:=by rw [mfderiv_eq_fderiv,fderiv_snd];rfl
    have c:=mfderiv_comp_apply (I:=L) (I':=I) (I'':=I) (f:=Prod.snd) (g:=(e.symm:(ℝ×ℝ)→C))
      z (vs.mdifferentiableAt (by decide)) (s.mdifferentiableAt (by decide)) a
    exact Prod.ext fst (c.trans (congrArg B snd))
  have col(a:E):J z a=D w (a.1,B a.2):=
    (mfderiv_comp_apply z (smooth.mdifferentiable (by decide) w) (dz.mdifferentiableAt (by decide)) a).trans (congrArg (D w) (zv a))
  have tcol:J z (1,0)=D w (1,0):=(col (1,0)).trans (congrArg (fun u:ℝ×ℝ=>D w ((1:ℝ),u)) B.map_zero)
  let g:=H.g (V w)
  have rad(a:E):g (J z (1,0)) (J z a)=0:=by
    have read:=metric w (1,0) (a.1,B a.2)
    change g (D w (1,0)) (D w (a.1,B a.2))=γ w.2 0 (B a.2) at read
    rw [tcol,col,read,map_zero];rfl
  let u:ℝ×ℝ:=(1,0);let v:ℝ×ℝ:=(0,1)
  let G:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)→L[ℝ]ℝ:=(ContinuousLinearMap.precomp ℝ B).comp ((γ w.2).comp B)
  have gr(a a':ℝ×ℝ):g (J z (0,a)) (J z (0,a'))=G a a':=
    (congrArg₂ (fun u v:SpaceTimeModel=>g u v) (col (0,a)) (col (0,a'))).trans (metric w (0,B a) (0,B a'))
  have gp(a:ℝ×ℝ)(an:a≠0):0<G a a:=pos w.2 (B a) (fun h=>an (inj (h.trans B.map_zero.symm)))
  have gs(a a':ℝ×ℝ):G a a'=G a' a:=(gr a a').symm.trans ((actualMetric_symmetry H.g H.lorentz (V w) _ _).trans (gr a' a))
  have ui:u≠0:=by intro h;have j:=congrArg Prod.fst h;change (1:ℝ)=0 at j;exact one_ne_zero j
  have vi(c:ℝ):v-c • u≠0:=by intro h;have j:=congrArg Prod.snd h;change (1:ℝ)-c*0=0 at j;linarith
  have gram:0<horizonScreenGramDet g (J z (0,u)) (J z (0,v)):=by
    have s:=rayGramDet_positive_of_residual G gs gp ui vi
    change 0<g (J z (0,u)) (J z (0,u))*g (J z (0,v)) (J z (0,v))-(g (J z (0,u)) (J z (0,v)))^2
    rw [gr,gr,gr];simpa only [rayGramDet,pow_two] using s
  have neg:g (J z (1,0)) (H.timeDirection (V w))<0:=by rw [tcol];exact direction w
  have one:g (J z (1,0)) (N w)=1:=(congrArg (fun n:SpaceTimeModel=>g n (N w)) tcol).trans (normal w).1
  have nul(a:ℝ×ℝ):g (J z (0,a)) (N w)=0:=(congrArg (fun n:SpaceTimeModel=>g n (N w)) (col (0,a))).trans ((normal w).2.1 (B a))
  have uniq:=other_end_actual_the_four_true_null_and_nonorthogonal_screen_slots_fix_the_transverse_vector_uniquely
    g (J z (1,0)) (J z (0,u)) (J z (0,v)) (H.timeDirection (V w)) (actualMetric_symmetry H.g H.lorentz (V w))
    (rad (1,0)) (rad (0,u)) (rad (0,v)) neg.ne gram.ne'
  refine ⟨smooth.contMDiffAt.comp z dz,?_,rad,neg,gram,(uniq.2 (N w) one (nul u) (nul v) (normal w).2.2).symm,?_⟩
  · intro a a' h
    have h':((a.1,B a.2):E)=(a'.1,B a'.2):=rank w ((col a).symm.trans (h.trans (col a')))
    have eqr:=congrArg (fun u:E=>u.1) h'
    have eqa:=congrArg (fun u:E=>u.2) h'
    exact Prod.ext eqr (inj eqa)
  · intro a
    have split:a=a.1 • ((1,0):E)+(0,a.2):=by
      apply Prod.ext
      · change a.1=a.1*1+0;ring
      · change a.2=a.1 • (0:ℝ×ℝ)+a.2;rw [smul_zero,zero_add]
    let g₀:ChartBilinear:=H.g (b z);let n₀:SpaceTimeModel:=N w
    let J₀:E→L[ℝ]SpaceTimeModel:=J z
    have one₀:g₀ (J₀ (1,0)) n₀=1:=one
    have zero₀:g₀ (J₀ (0,a.2)) n₀=0:=nul a.2
    have calc':g₀ (J₀ (a.1 • ((1,0):E)+(0,a.2))) n₀=a.1:=by
      simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,one₀,zero₀,mul_one,add_zero]
    exact (congrArg (fun s:E=>g₀ (J₀ s) n₀) split).trans calc'
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.writing_the_same_material_immersion_in_any_of_its_true_angle_charts_pays_its_rank_screen_and_the_same_transverse_null_on_the_whole_open_room

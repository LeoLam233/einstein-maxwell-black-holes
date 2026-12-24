import integration_tod3.SpinActualOriginalSphericalCollarUsesOneNativeAnnularSpatialChart
import integration_tod3.RestActualOriginalClosedOrbitTails

namespace EMClassification.Tod4
open Set Filter Function Metric Topology
open Tod3.SpinObstruction Tod3.RestHarmonic
open scoped Topology Manifold ContDiff
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The original selected far labels themselves, not a second outer
representative, form an open logarithmic product. The real forward
and inverse readouts use the same original orbit injection. Its closed
deep sets are exactly the actual old selected radius cuts. -/
theorem c30rTod5_the_actual_old_far_label_injection_has_its_own_exact_logarithmic_spherical_product
    (H : ClassificationInput (M:=M) (S:=S)) (r : ℝ) (hr : H.R<r) :
    let Q := OrbitSpace H.flow H.outside
    let Y := ActualEndUnitSphere
    ∃ e : OpenPartialHomeomorph Q (ℝ×Y),
      e.source=H.actualTailQuotient '' {u : H.FarLabel | r<‖u.val‖} ∧
      e.target=Ioi (Real.log r) ×ˢ (univ : Set Y) ∧
      (∀ u : H.FarLabel,r<‖u.val‖→
        (e (H.actualTailQuotient u)).1=Real.log ‖u.val‖ ∧
        (e (H.actualTailQuotient u)).2.val=‖u.val‖⁻¹ • u.val) ∧
      (∀ (w : ℝ×Y),w∈e.target→∃ u : H.FarLabel,
        u.val=Real.exp w.1 • w.2.val ∧ e.symm w=H.actualTailQuotient u) ∧
      (∀ a,Real.log r<a→
        {q : Q | q∈e.source ∧ a≤(e q).1}=
          H.actualTailQuotient '' {u : H.FarLabel | Real.exp a≤‖u.val‖}) ∧
      ∃ b > Real.log r,∀ a≥b,IsClosed {q : Q | q∈e.source ∧ a≤(e q).1} := by
  classical
  intro Q Y
  have hH : 0<H.R := H.selectedEnd.R₀_pos.trans H.beyond_original_radius
  have rp : 0<r := hH.trans hr
  obtain ⟨x,hx⟩ := (actualFarSpatialTail_pathConnected H.R hH.le).nonempty
  letI : Nonempty H.FarLabel := ⟨⟨x,hx⟩⟩
  let G : H.FarLabel→Q := H.actualTailQuotient
  have emb : Topology.IsOpenEmbedding G := H.actualTailQuotient_openEmbedding
  let E : OpenPartialHomeomorph H.FarLabel Q := emb.toOpenPartialHomeomorph G
  have Es : E.source=univ := emb.toOpenPartialHomeomorph_source G
  have Er : ∀ z,E z=G z := fun z=>congrFun (emb.toOpenPartialHomeomorph_apply G) z
  let u (q : Q) : SpaceModel := (E.symm q).val
  have uG (z : H.FarLabel) : u (G z)=z.val := by
    change (E.symm (G z)).val=z.val
    rw [←Er z,E.left_inv (Es.symm ▸ mem_univ z)]
  have up (q : Q) : 0<‖u q‖ := hH.trans (E.symm q).property
  let qR (q : Q) : ℝ := ‖u q‖
  let U : Set Q := E.target∩qR ⁻¹' Ioi r
  let V : Set (ℝ×Y) := Ioi (Real.log r) ×ˢ univ
  have uc : ContinuousOn u E.target := continuous_subtype_val.comp_continuousOn E.symm.continuousOn
  have qRC : ContinuousOn qR E.target := uc.norm
  have Uo : IsOpen U := qRC.isOpen_inter_preimage E.open_target isOpen_Ioi
  let f (q : Q) : ℝ×Y := (Real.log (qR q),
    ⟨(qR q)⁻¹ • u q,by
      change (qR q)⁻¹ • u q ∈ Metric.sphere (0:SpaceModel) 1
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr (up q)).le,inv_mul_cancel₀ (up q).ne']⟩)
  have unit (v : Y) : ‖v.val‖=1 := by
    have pos : v.val ∈ Metric.sphere (0:SpaceModel) 1 := v.property
    simpa only [Metric.mem_sphere,dist_zero_right] using pos
  let g (w : ℝ×Y) : ℝ := max r (Real.exp w.1)
  have gp (w : ℝ×Y) : 0<g w := rp.trans_le (le_max_left _ _)
  have kn (w : ℝ×Y) : ‖g w • w.2.val‖=g w := by
    rw [norm_smul,Real.norm_of_nonneg (gp w).le,unit,mul_one]
  let k (w : ℝ×Y) : H.FarLabel :=
    ⟨g w • w.2.val,by
      change H.R<‖g w • w.2.val‖
      rw [kn]
      exact hr.trans_le (le_max_left _ _)⟩
  have kC : Continuous k :=
    (((continuous_const.max (Real.continuous_exp.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have kR {w : ℝ×Y} (W : w∈V) : r<Real.exp w.1 :=
    (Real.log_lt_iff_lt_exp rp).mp W.1
  have fk (w : ℝ×Y) (W : w∈V) : f (G (k w))=w := by
    have gu : u (G (k w))=g w • w.2.val := uG (k w)
    have gr : qR (G (k w))=g w := (congrArg (fun z : SpaceModel=>‖z‖) gu).trans (kn w)
    have gE : g w=Real.exp w.1 := max_eq_right (kR W).le
    apply Prod.ext
    · change Real.log (qR (G (k w)))=w.1
      rw [gr,gE,Real.log_exp]
    · apply Subtype.ext
      change (qR (G (k w)))⁻¹ • u (G (k w))=w.2.val
      rw [gr,gu,smul_smul,inv_mul_cancel₀ (gp w).ne',one_smul]
  have kg (q : Q) (Qq : q∈U) : G (k (f q))=q := by
    have kr : k (f q)=E.symm q := by
      apply Subtype.ext
      have b : r≤qR q := Qq.2.le
      change max r (Real.exp (Real.log (qR q))) • ((qR q)⁻¹ • u q)=u q
      rw [Real.exp_log (up q),max_eq_right b,smul_smul,mul_inv_cancel₀ (up q).ne',one_smul]
    rw [kr,←Er]
    exact E.right_inv Qq.1
  have raw_to_U (z : H.FarLabel) (h : r<‖z.val‖) : G z∈U := by
    have Ez : E z∈E.target := E.map_source (Es.symm ▸ mem_univ z)
    refine ⟨(Er z) ▸ Ez,?_⟩
    change r<‖u (G z)‖
    rw [uG z]
    exact h
  have fc : ContinuousOn f U := by
    intro q Qq
    have uq : ContinuousAt u q := (uc.mono inter_subset_left).continuousAt (Uo.mem_nhds Qq)
    have rq : ContinuousAt qR q := uq.norm
    have lg : ContinuousAt (fun z : Q=>Real.log (qR z)) q :=
      (Real.continuousAt_log (up q).ne').comp_of_eq rq rfl
    have acu : ContinuousOn (fun z : Q=>(qR z)⁻¹ • u z) U :=
      ((qRC.mono inter_subset_left).inv₀ (fun z _=>(up z).ne')).smul (uc.mono inter_subset_left)
    have C : ContinuousOn (fun z : Q=>(f z).2) U := by
      rw [continuousOn_iff_continuous_restrict]
      exact (acu.restrict).subtype_mk _
    exact (lg.prodMk (C.continuousAt (Uo.mem_nhds Qq))).continuousWithinAt
  let A : OpenPartialHomeomorph Q (ℝ×Y) :=
    { toFun := f,invFun := fun w=>G (k w),source := U,target := V
      map_source' := fun q Qq=>⟨Real.log_lt_log rp Qq.2,mem_univ _⟩
      map_target' := fun w W=>raw_to_U (k w) (by change r<‖g w • w.2.val‖; rw [kn]; exact (kR W).trans_le (le_max_right _ _))
      left_inv' := kg,right_inv' := fk
      open_source := Uo,open_target := isOpen_Ioi.prod isOpen_univ
      continuousOn_toFun := fc,continuousOn_invFun := (emb.continuous.comp kC).continuousOn }
  have layer (a : ℝ) (ar : Real.log r<a) :
      {q : Q | q∈A.source ∧ a≤(A q).1} =
        H.actualTailQuotient '' {z : H.FarLabel | Real.exp a≤‖z.val‖} := by
    have ra : r<Real.exp a := (Real.log_lt_iff_lt_exp rp).mp ar
    ext q
    constructor
    · intro h
      have al : a≤Real.log (qR q) := h.2
      refine ⟨E.symm q,(Real.le_log_iff_exp_le (up q)).mp al,?_⟩
      exact (Er (E.symm q)).symm.trans (E.right_inv h.1.1)
    · rintro ⟨z,hz,rfl⟩
      refine ⟨raw_to_U z (ra.trans_le hz),?_⟩
      change a≤Real.log ‖u (G z)‖
      rw [uG z]
      exact (Real.le_log_iff_exp_le (hH.trans z.property)).mpr hz
  refine ⟨A,?_,rfl,?_,?_,layer,?_⟩
  · ext q
    constructor
    · intro Qq
      refine ⟨E.symm q,Qq.2,?_⟩
      exact (Er (E.symm q)).symm.trans (E.right_inv Qq.1)
    · rintro ⟨z,zr,rfl⟩
      exact raw_to_U z zr
  · intro z _
    change Real.log ‖u (G z)‖=Real.log ‖z.val‖ ∧
      ‖u (G z)‖⁻¹ • u (G z)=‖z.val‖⁻¹ • z.val
    rw [uG z]
    exact ⟨rfl,rfl⟩
  · intro w W
    refine ⟨k w,?_,rfl⟩
    change g w • w.2.val=Real.exp w.1 • w.2.val
    rw [show g w=Real.exp w.1 from max_eq_right (kR W).le]
  obtain ⟨B,hB,cB⟩ := rest_mass_actual_original_closed_tails_in_same_orbit H
  let p := max (r+1) B
  have rp' : r<p := (lt_add_one r).trans_le (le_max_left _ _)
  have pp : 0<p := rp.trans rp'
  have lp : Real.log r<Real.log p := Real.log_lt_log rp rp'
  refine ⟨Real.log p,lp,fun a ha=>?_⟩
  rw [layer a (lp.trans_le ha)]
  exact cB _ ((le_max_right _ _).trans ((Real.log_le_iff_le_exp pp).mp ha))

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_actual_old_far_label_injection_has_its_own_exact_logarithmic_spherical_product

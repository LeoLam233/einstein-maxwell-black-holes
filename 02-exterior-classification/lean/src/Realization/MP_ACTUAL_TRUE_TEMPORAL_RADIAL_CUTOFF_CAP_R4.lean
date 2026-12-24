import TOD2_REALIZATION_MP_ACTUAL_SIGNED_UNIFORM_COMPACT_PHYSICAL_COLLAR
import TOD2_REALIZATION_MP_ACTUAL_SIGNED_NATIVE_ANALYTIC_ALL_ROWS_R10

/-! The true MP exterior temporal cut uses the primitive of a
nonnegative cutoff times ((m/r+h0)^2-C). A same-sphere, uniform
strict bound compares it with the actual H^2; the singular
principal factor alone is not substituted for the native field. -/
namespace EMClassification.MPCenters
open Set Function Filter TopologicalSpace KNConverse
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {k:ℕ}

theorem mp_actual_original_radial_cutoff_derivative_has_uniform_physical_temporal_cap
    (P:MPCenters k) (i:Fin k) :
    ∃ C > 0, ∃ δ > 0, ∀ (r:ℝ) (n:KNUnitDirection), 0 < r → r < δ →
      ∀ (sep:∀ j:Fin k,P.actualMPBlowupPosition i r n.val≠P.center j),
      0<(P.mass i/r+P.actualMPRegularBase i)^2-C ∧
      (P.mass i/r+P.actualMPRegularBase i)^2-C <
        (P.H ⟨P.actualMPBlowupPosition i r n.val,sep⟩)^2 := by
  let _ : CompactSpace KNUnitDirection:=kn_actual_unit_direction_true_compact_space
  let m:=P.mass i
  let H0:=P.actualMPRegularBase i
  let h:=fun x:ℝ×Spatial=>P.actualMPRegularSignedFactor i x.1 x.2
  let v:=fun n:KNUnitDirection=>h (0,n.val)
  have own (n:Spatial) (j:Fin k) (J:j≠i) : P.actualMPBlowupPosition i 0 n≠P.center j := by
    intro E
    exact J (P.distinct (by simpa [actualMPBlowupPosition] using E)).symm
  have vc : Continuous v := continuous_iff_continuousAt.mpr (fun n=>by
    have H : ContinuousAt h (0,n.val):=(P.actualMPRegularSignedFactor_analyticAt i (0,n.val) (own n.val)).continuousAt
    have cb : ContinuousAt (fun n:KNUnitDirection=>((0:ℝ),n.val)) n:=continuousAt_const.prodMk continuous_subtype_val.continuousAt
    exact H.comp (f:=fun n:KNUnitDirection=>((0:ℝ),n.val)) cb)
  obtain ⟨B,Bmax⟩:=(isCompact_range vc.abs).bddAbove
  let C:=2*m*max 0 B+1
  have m0 : 0<m:=P.mass_pos i
  have C0 : 0<C := by
    dsimp only [C]
    have Q : 0≤2*m*max 0 B:=mul_nonneg (mul_nonneg (by norm_num) m0.le) (le_max_left _ _)
    linarith only [Q]
  let L:=fun x:ℝ×Spatial=>m+H0*x.1
  let A:=fun x:ℝ×Spatial=>(L x)^2-C*x.1^2
  let K:=fun x:ℝ×Spatial=>C+2*L x*h x+x.1^2*(h x)^2
  let O:Set (ℝ×Spatial):={x|(∀j:Fin k,j≠i→P.actualMPBlowupPosition i x.1 x.2≠P.center j) ∧
    0<A x∧0<K x}
  have root (n:KNUnitDirection):(0,n.val)∈O := by
    refine ⟨own n.val,?_,?_⟩
    · simpa [A,L] using sq_pos_of_pos m0
    · have Y : |v n|≤max 0 B := (Bmax ⟨n,rfl⟩).trans (le_max_right _ _)
      have R : -max 0 B≤v n := (neg_le_neg Y).trans (neg_abs_le _)
      have M := mul_le_mul_of_nonneg_left R (mul_nonneg (by norm_num) m0.le : 0≤2*m)
      have T : 0<C+2*m*v n := by dsimp only [C];linarith only [M]
      simpa [K,L,v] using T
  have op : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    intro x X
    have hc : ContinuousAt h x:=(P.actualMPRegularSignedFactor_analyticAt i x X.1).continuousAt
    have lc : Continuous L:=by unfold L;fun_prop
    have Ac : Continuous A:=(lc.pow 2).sub (continuous_const.mul (continuous_fst.pow 2))
    have Kc : ContinuousAt K x :=
      (continuousAt_const.add ((continuousAt_const.mul lc.continuousAt).mul hc)).add
        ((continuous_fst.continuousAt.pow 2).mul (hc.pow 2))
    have pc : Continuous (fun z:ℝ×Spatial=>P.actualMPBlowupPosition i z.1 z.2) :=
      continuous_const.add (continuous_fst.smul continuous_snd)
    have sep (j:Fin k): ∀ᶠz in 𝓝 x,j≠i→P.actualMPBlowupPosition i z.1 z.2≠P.center j := by
      by_cases J:j=i
      · exact Eventually.of_forall (fun _ N=>False.elim (N J))
      · exact (pc.continuousAt.eventually_ne (X.1 j J)).mono (fun _ u _=>u)
    exact (Filter.eventually_all.mpr sep).and
      ((Ac.continuousAt.eventually (Ioi_mem_nhds X.2.1)).and (Kc.eventually (Ioi_mem_nhds X.2.2)))
  obtain ⟨δ,δ0,room⟩:=mp_actual_spherical_root_tube_neighborhood_is_one_uniform_signed_width O op root
  refine ⟨C,C0,δ,δ0,fun r n r0 R sep=>?_⟩
  have S:=room r n (by rwa [abs_of_pos r0])
  let x:=(r,n.val)
  let J:=P.mass i/r+P.actualMPRegularBase i
  have Jx : J=L x/r := by
    change m/r+H0=(m+H0*r)/r
    field_simp [r0.ne']
  have Hx : P.H ⟨P.actualMPBlowupPosition i r n.val,sep⟩=J+r*h x :=
    P.actualMP_harmonic_factor_exact_blowup i r n.val r0 n.property sep
  have q : r^2*(J^2-C)=A x := by
    rw [Jx]
    change r^2*((L x/r)^2-C)=(L x)^2-C*r^2
    field_simp [r0.ne']
  have d : 0<r^2:=sq_pos_of_pos r0
  have Cprice : 0<J^2-C := by
    by_contra! B
    have M := mul_nonpos_of_nonneg_of_nonpos d.le B
    rw [q] at M
    exact (not_lt_of_ge M) S.2.1
  have k : (J+r*h x)^2-(J^2-C)=K x := by
    have f : r*J=L x := by rw [Jx];field_simp [r0.ne']
    change (J+r*h x)^2-(J^2-C)=C+2*L x*h x+r^2*(h x)^2
    nlinarith only [congrArg (fun u:ℝ=>2*u*h x) f]
  rw [Hx]
  exact ⟨Cprice,sub_pos.mp (k.symm ▸ S.2.2)⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_original_radial_cutoff_derivative_has_uniform_physical_temporal_cap

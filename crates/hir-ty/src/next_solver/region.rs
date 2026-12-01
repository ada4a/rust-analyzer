//! Things related to regions.

use hir_def::LifetimeParamId;
use intern::{Interned, impl_internable};
use macros::{GenericTypeVisitable, extension};
use rustc_type_ir::{Interner, RegionVid};

use crate::next_solver::{
    GenericArg, InternedWrapper, OutlivesPredicate, SolverDefId, impl_foldable_for_interned_slice,
    impl_stored_interned, interned_slice, interner::DbInterner,
};

pub type Region<'db> = rustc_type_ir::Region<DbInterner<'db>>;
pub type RegionKind<'db> = rustc_type_ir::RegionKind<DbInterner<'db>>;
pub type RegionConstraint<'db> = rustc_type_ir::RegionConstraint<DbInterner<'db>>;

/// shim for [`rustc_type_ir::region_constraint`]
pub mod region_constraint {
    use super::DbInterner;

    pub type Assumptions<'db> = rustc_type_ir::region_constraint::Assumptions<DbInterner<'db>>;
    pub type RegionConstraint<'db> =
        rustc_type_ir::region_constraint::RegionConstraint<DbInterner<'db>>;
}

#[derive(PartialEq, Eq, Hash, GenericTypeVisitable)]
#[repr(align(4))] // Required for `GenericArg` bit-tagging.
pub struct RegionInterned(RegionKind<'static>);

impl_internable!(gc; RegionInterned);
impl_stored_interned!(RegionInterned, Region(upstreamed), StoredRegion);

const _: () = {
    const fn is_copy<T: Copy>() {}
    is_copy::<Region<'static>>();
};

/// You should use [`Region::new`] instead of this, if you can
pub fn region_new_without_interner<'db>(kind: RegionKind<'db>) -> Region<'db> {
    let kind = unsafe { std::mem::transmute::<RegionKind<'db>, RegionKind<'static>>(kind) };
    rustc_type_ir::Region(Interned::new_gc(RegionInterned(kind)).into())
}

#[extension(pub trait RegionExt<'db>)]
impl<'db> Region<'db> {
    // FIXME(ada4a): remove once we update past ~0.175, as this will have been upstreamed
    fn new_early_param(interner: DbInterner<'db>, early_bound_region: EarlyParamRegion) -> Self {
        interner.intern_region(RegionKind::ReEarlyParam(early_bound_region))
    }

    // FIXME(ada4a): remove once we update past ~0.175, as this will have been upstreamed
    fn new_var(interner: DbInterner<'db>, v: RegionVid) -> Region<'db> {
        let Some(region) = interner.preinterned_region_var(v) else {
            return interner.intern_region(RegionKind::ReVar(v));
        };
        region
    }

    // FIXME: upstream
    fn new_erased(interner: DbInterner<'db>) -> Region<'db> {
        interner.default_types().regions.erased
    }

    fn new_late_param(
        interner: DbInterner<'db>,
        scope: SolverDefId<'db>,
        bound_region: BoundRegion<'db>,
    ) -> Region<'db> {
        let late_bound_region = LateParamRegion { scope, bound_region };
        interner.intern_region(RegionKind::ReLateParam(late_bound_region))
    }

    // FIXME(ada4a): remove in favor of `new_error` once we update past ~0.175, as this will have been upstreamed
    fn error(interner: DbInterner<'db>) -> Self {
        interner.default_types().regions.error
    }
}

impl<'db> rustc_type_ir::intern::Interned<DbInterner<'db>>
    for InternedWrapper<'db, RegionInterned>
{
    type Value = RegionKind<'db>;

    fn get(self) -> Self::Value {
        let inner = self.0.0;
        unsafe { std::mem::transmute::<RegionKind<'static>, RegionKind<'db>>(inner) }
    }
}

pub type PlaceholderRegion<'db> = rustc_type_ir::PlaceholderRegion<DbInterner<'db>>;

#[derive(Copy, Clone, PartialEq, Eq, Hash)]
pub struct EarlyParamRegion {
    // FIXME: See `ParamTy`.
    pub id: LifetimeParamId,
    pub index: u32,
}

#[derive(Copy, Clone, PartialEq, Eq, Hash, GenericTypeVisitable)]
/// Represents a liberated late-bound function lifetime parameter.
///
/// This denotes some region at least as big as `scope`. It is similar to a placeholder region
/// created when entering a binder, except it always lives in the root universe.
pub struct LateParamRegion<'db> {
    pub scope: SolverDefId<'db>,
    pub bound_region: BoundRegion<'db>,
}

impl std::fmt::Debug for LateParamRegion<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "ReLateParam({:?}, {:?})", self.scope, self.bound_region)
    }
}

pub type BoundRegion<'db> = rustc_type_ir::BoundRegion<DbInterner<'db>>;
pub type BoundRegionKind<'db> = rustc_type_ir::BoundRegionKind<DbInterner<'db>>;

impl rustc_type_ir::inherent::ParamLike for EarlyParamRegion {
    fn index(self) -> u32 {
        self.index
    }
}

impl std::fmt::Debug for EarlyParamRegion {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "#{}", self.index)
        // write!(f, "{}/#{}", self.name, self.index)
    }
}

type GenericArgOutlivesPredicate<'db> = OutlivesPredicate<'db, GenericArg<'db>>;

interned_slice!(
    RegionAssumptionsStorage,
    RegionAssumptions,
    StoredRegionAssumptions,
    region_assumptions,
    GenericArgOutlivesPredicate<'db>,
    GenericArgOutlivesPredicate<'static>,
);
impl_foldable_for_interned_slice!(RegionAssumptions);

declare module "*.module.css" {
  const classes: Record<string, string>;
  // eslint-disable-next-line import/no-default-export -- CSS-module imports are default-exported by convention.
  export default classes;
}
